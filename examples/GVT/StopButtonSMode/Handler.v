(******************************************************************************)
(* Copyright (c) 2020 Steven Keuchel, Dominique Devriese, Sander Huyghebaert  *)
(* All rights reserved.                                                       *)
(*                                                                            *)
(* Redistribution and use in source and binary forms, with or without         *)
(* modification, are permitted provided that the following conditions are     *)
(* met:                                                                       *)
(*                                                                            *)
(* 1. Redistributions of source code must retain the above copyright notice,  *)
(*    this list of conditions and the following disclaimer.                   *)
(*                                                                            *)
(* 2. Redistributions in binary form must reproduce the above copyright       *)
(*    notice, this list of conditions and the following disclaimer in the     *)
(*    documentation and/or other materials provided with the distribution.    *)
(*                                                                            *)
(* THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS        *)
(* "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED  *)
(* TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR *)
(* PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR          *)
(* CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL,      *)
(* EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO,        *)
(* PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR         *)
(* PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF     *)
(* LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING       *)
(* NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS         *)
(* SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.               *)
(******************************************************************************)

From Stdlib Require Import
     ZArith.ZArith
     Lists.List
     Strings.String.
From Katamaran Require Import
     Base
     Bitvector
     SmallStep.Step
     RiscvPmp.GVT.PmpCheck
     RiscvPmp.GVT.Spec
     RiscvPmp.GVT.TotalVerifier
     RiscvPmp.GVT.IrisModel
     RiscvPmp.GVT.IrisInstance
     RiscvPmp.GVT.Machine
     RiscvPmp.GVT.Logic
     RiscvPmp.GVT.trace
     RiscvPmp.iostate
     RiscvPmp.GVT.Sig
     RiscvPmp.GVT.Target
     RiscvPmp.GVT.StopButtonSMode.Layout
     RiscvPmp.GVT.StopButtonSMode.Kernel
     RiscvPmp.GVT.StopButtonSMode.InitChain.
From Katamaran Require
     RiscvPmp.GVT.Contracts
     RiscvPmp.GVT.LoopVerification
     RiscvPmp.GVT.Model.
From iris.base_logic Require lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac big_op.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident proofmode.
From stdpp Require namespaces.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import env.notations.
Import ListNotations.
Open Scope ctx_scope.

Import iris.program_logic.weakestpre.
Import iris.proofmode.proofmode.

Import MicroSail.ShallowExecutor.

Import RiscvPmp.GVT.Contracts.
Import RiscvPmpIrisPrelims RiscvPmpIrisBase.
Import RiscvPmpIrisInstancePredicates.
Import RiscvPmpIrisInstance.
Import RiscvPmpBlockVerifSpec.
Import RiscvPmpIrisInstanceWithContracts.
Import RiscvPmpShallowExec.


(* Block verification for the handler blocks of the S-mode StopButton
   femtokernel: the trap handler (.femto_handler) and the two .text
   routines it calls into, virtio_btn_irq_handler and
   virtio_btn_handle_byte. The init chain lives in InitChain.v; the
   assertions and Ltac defined there are available here, with the
   exception of its section-local notations, which are repeated below.

   The blocks are specified for safety, in three layers as in InitChain.v:
   per-block assertions, one VC and satisfiability lemma per block
   (Layer 1), and one Iris Hoare triple per block (Layer 2). Composing the
   triples along the control-flow graph is Integrity.v's job.

   SAFETY-STYLE TRIPLES. Unlike the U-mode handler, this handler passes
   values between blocks in registers (dispatch codes, loop counters, the
   event accumulator). Most of those values do not matter for safety, so
   they stay existential: asn_regs_ptsto owns every register whose value
   is irrelevant, and a block pins a register only where a later block
   dereferences or returns through it (sp, and ra around the two calls).
   Dispatch postconditions are plain disjunctions over the successor
   addresses, without the branch conditions; strengthen them here when
   Integrity.v needs a condition, not before.

   The exception is the button path. The IO protocol (Sig.v) records the
   button events the kernel reads and requires the next decision to be
   the one they call for, so the event accumulator is tied to the ghost
   state: t6 in the virtqueue loop, a0 while the decoder runs, t1 on the
   way back to __button (asn_iostate_acc, asn_iostate_byte,
   asn_iostate_tail, asn_iostate_ret). The decoder's dispatch posts carry
   their branch conditions for the same reason.

   CONTROL-FLOW GRAPH, with the pinned context on each edge:

     handler_block0 -+-> handler_block1 -+-> handler_block2 -+-> handler_block3 -> skip_done_loop
       (saves the    |     (ecall?)      |   (LED fault?)    |
        frame)       |                   |                   +-> update_mmio -> skip_done_loop
                     |                   +-> sbi_ecall_block0 ...
                     +-> isr_block0 -+-> isr_block1/2/3 -> mtip / forward_s_mode / unhandled
                                     +-> button_block0 -> virtio_irq_block0 -> head <-> body/tail
                                                            head -> exit -> button_block1 -> rr

   Everything between handler_block0 and rr runs with sp = frame_addr
   (the M-mode stack frame), except the virtio_btn_irq_handler blocks,
   which run one word lower with the spilled ra pinned.

   Σ__csrs and CSRVals in InitChain.v were written for these blocks: the
   handler owns every CSR it saves and restores, so its assertions are
   parameterised over a valuation rather than naming values one by one.

*)

Section Handler.
  Import bv.notations.
  Import ListNotations.
  Import TermNotations.
  Import asn.notations.
  Import RiscvPmp.GVT.Sig.

  Open Scope hex_Z_scope.

  Local Notation "e1 ',ₜ' e2" := (term_binop bop.pair e1 e2) (at level 100).

  (* Repeated from InitChain.v: Local Notation does not survive the end of a
     section, let alone the end of a file. If these grow, or the handler ends
     up needing more of InitChain's definitions than expected, hoist both
     into a StopButtonSMode/Assertions.v that the two files share. *)
  Local Notation asn_mmio_trace_state_inv := (asn.chunk (chunk_user (mmio_state_trace bytes_per_word) [env])).
  Local Notation asn_mmio_state_pred s := (asn.chunk (chunk_user (mmio_state bytes_per_word) [s])).
  Local Notation asn_mmio_read_valid a s := (asn.formula (formula_user (mmio_read_valid bytes_per_word) [a; s])).
  Local Notation asn_mmio_event a v t s s' := (asn.formula (formula_user (mmio_event bytes_per_word) [a; v; t; s; s'])).

  Local Notation asn_pmp_addr_access l m := (asn.chunk (chunk_user pmp_addr_access [l; m])).
  Local Notation asn_pmp_entries l := (asn.chunk (chunk_user pmp_entries [l])).

  (* ---------------------------------------------------------------------- *)
  (* The M-mode stack frame                                                 *)
  (* ---------------------------------------------------------------------- *)

  (* handler_block0 moves sp from mscratch (__kernel_stack_top) down by 48
     and saves the trapped context's ra, t0-t6, a0, a1, a6 and a7 there;
     virtio_btn_irq_handler pushes its ra one word further down. Safety
     does not track the saved values, so every slot is existential; only
     the spilled ra is ever pinned, because virtio_irq_exit returns
     through it. *)
  Definition frame_addr    : N := Eval compute in (kernel_stack_top_addr - 48)%N.
  Definition frame_ra_addr : N := Eval compute in (kernel_stack_top_addr - 52)%N.

  (* The frame is kernel RAM, above the kernel's data words and below the
     stack top. *)
  Goal (Layout.rx_used_seen + 4 <= frame_ra_addr
        /\ kernel_stack_top_addr <= Layout.adversary_ram_start)%N.
  Proof. split; now vm_compute. Qed.

  Definition asn_frame_word {Σ} (a : N) : Assertion Σ :=
    (∃ "v", term_val ty_xlenbits (bv.of_N a) ↦ₘ term_var "v").

  Definition asn_handler_frame {Σ} : Assertion Σ :=
    asn_frame_word (frame_addr + 0)  ∗ asn_frame_word (frame_addr + 4)  ∗
    asn_frame_word (frame_addr + 8)  ∗ asn_frame_word (frame_addr + 12) ∗
    asn_frame_word (frame_addr + 16) ∗ asn_frame_word (frame_addr + 20) ∗
    asn_frame_word (frame_addr + 24) ∗ asn_frame_word (frame_addr + 28) ∗
    asn_frame_word (frame_addr + 32) ∗ asn_frame_word (frame_addr + 36) ∗
    asn_frame_word (frame_addr + 40) ∗ asn_frame_word (frame_addr + 44).

  (* ---------------------------------------------------------------------- *)
  (* The iostate word and the IO-protocol ghost state                       *)
  (* ---------------------------------------------------------------------- *)

  (* The word itself is the IO register: the IO invariant
     (asn_mmio_trace_state_inv) owns it, in step with the ghost state's
     decision, so a block owns only the ghost state fragment. Reads of the
     word tell the block the decision (Mmio_event_prot_reg_read), writes set
     it (IOWreg).

     The ghost state also records the button events read since the last
     decision (Sig.v, bits 1 and 2 of the state). Outside the button path
     there are none: asn_iostate_idle. Inside virtio_btn_irq_handler the
     kernel accumulates them in t6, as 8 (reset) and 16 (stop); term_acc is
     that accumulator as a function of the state, (s & 6) << 2. *)
  Definition term_acc {Σ} (s : Term Σ ty_iostate) : Term Σ ty_xlenbits :=
    term_binop bop.shiftl
      (term_binop bop.bvand (term_unop uop.zext s) (term_val ty_xlenbits [bv 6]))
      (term_val ty_xlenbits [bv 2]).

  Definition asn_iostate_idle {Σ} : Assertion Σ :=
    ∃ "s", (asn_mmio_state_pred (term_var "s") ∗
            term_binop bop.bvand (term_var "s") (term_val ty_iostate [bv 6])
              = term_val ty_iostate bv.zero).

  (* From virtio_irq_block0's li t6, 0 through the loop: t6 is the
     accumulator of the state. *)
  Definition asn_iostate_acc {Σ} : Assertion Σ :=
    ∃ "s", ∃ "t6", (asn_mmio_state_pred (term_var "s") ∗
                    x31 ↦ term_var "t6" ∗
                    term_var "t6" = term_acc (term_var "s")).

  (* After the event byte is read into a0 and before it is decoded: the
     state already holds the byte's events (IORbtn), t6 does not yet. One
     relation per decoder outcome: 'r' adds 8, 's' adds 16, anything else
     24. virtio_btn_handle_byte narrows the disjunction branch by branch. *)
  Definition asn_rx_r {Σ} (a0 t6 acc : Term Σ ty_xlenbits) : Assertion Σ :=
    a0 = term_val ty_xlenbits [bv 0x72] ∗
    term_binop bop.bvor t6 (term_val ty_xlenbits [bv 0x8]) = acc.
  Definition asn_rx_s {Σ} (a0 t6 acc : Term Σ ty_xlenbits) : Assertion Σ :=
    a0 = term_val ty_xlenbits [bv 0x73] ∗
    term_binop bop.bvor t6 (term_val ty_xlenbits [bv 0x10]) = acc.
  Definition asn_rx_o {Σ} (a0 t6 acc : Term Σ ty_xlenbits) : Assertion Σ :=
    a0 != term_val ty_xlenbits [bv 0x72] ∗
    a0 != term_val ty_xlenbits [bv 0x73] ∗
    term_binop bop.bvor t6 (term_val ty_xlenbits [bv 0x18]) = acc.

  (* The byte read, t6 and a0 pinned, with what is known about them: rel
     names a0, t6 and the accumulator of the state as term_var "a0",
     term_var "t6" and term_acc (term_var "s"). A notation, like
     asn_mepc_parcel below, so that it elaborates under the binders. *)
  Local Notation asn_iostate_byte rel :=
    (∃ "s", ∃ "t6", ∃ "a0", (asn_mmio_state_pred (term_var "s") ∗
                             x31 ↦ term_var "t6" ∗ x10 ↦ term_var "a0" ∗
                             rel))%asn.
  Local Notation rx_r := (asn_rx_r (term_var "a0") (term_var "t6") (term_acc (term_var "s"))).
  Local Notation rx_s := (asn_rx_s (term_var "a0") (term_var "t6") (term_acc (term_var "s"))).
  Local Notation rx_o := (asn_rx_o (term_var "a0") (term_var "t6") (term_acc (term_var "s"))).

  (* Back from the decoder, before the or into t6: t6 | t1 is the
     accumulator of the state. *)
  Definition asn_iostate_tail {Σ} : Assertion Σ :=
    ∃ "s", ∃ "t6", ∃ "t1", (asn_mmio_state_pred (term_var "s") ∗
                            x31 ↦ term_var "t6" ∗ x6 ↦ term_var "t1" ∗
                            term_binop bop.bvor (term_var "t6") (term_var "t1")
                              = term_acc (term_var "s")).

  (* virtio_btn_irq_handler's return value in t1: the accumulator. *)
  Definition asn_iostate_ret {Σ} : Assertion Σ :=
    ∃ "s", ∃ "t1", (asn_mmio_state_pred (term_var "s") ∗
                    x6 ↦ term_var "t1" ∗
                    term_var "t1" = term_acc (term_var "s")).

  (* ---------------------------------------------------------------------- *)
  (* Register context bundles                                               *)
  (* ---------------------------------------------------------------------- *)

  (* Each bundle owns all 31 GPRs, mscratch and the spilled-ra word, and
     pins exactly what the blocks of its region rely on. mscratch holds
     the trapped context's sp from handler_block0 to rr, and safety does
     not care what that is. *)

  (* At handler_block0: the trap just happened, nothing is pinned yet. *)
  Definition asn_handler_ctx_entry {Σ} : Assertion Σ :=
    asn_regs_ptsto ∅ ∗
    mscratch ↦ term_val ty_xlenbits (bv.of_N kernel_stack_top_addr) ∗
    asn_frame_word frame_ra_addr.

  (* The handler proper: sp at the frame. The _with variants leave the
     registers in pinned (besides sp) to the caller's assertion, which
     pins them itself (t6, t1, a0 on the button path). *)
  Definition asn_handler_ctx_main_with {Σ : LCtx} (pinned : gset (Reg ty_xlenbits)) : Assertion Σ :=
    asn_regs_ptsto pinned ∗
    x2 ↦ term_val ty_xlenbits (bv.of_N frame_addr) ∗
    (∃ "v", mscratch ↦ term_var "v") ∗
    asn_frame_word frame_ra_addr.
  Definition asn_handler_ctx_main {Σ} : Assertion Σ :=
    asn_handler_ctx_main_with {[x2]}.

  (* Between button_block0's jal and virtio_irq_block0's push: ra holds
     the return point in __button. *)
  Definition asn_handler_ctx_call {Σ} : Assertion Σ :=
    asn_regs_ptsto {[x1; x2]} ∗
    x1 ↦ term_val ty_xlenbits (bv.of_N button_block1_addr) ∗
    x2 ↦ term_val ty_xlenbits (bv.of_N frame_addr) ∗
    (∃ "v", mscratch ↦ term_var "v") ∗
    asn_frame_word frame_ra_addr.

  (* Inside virtio_btn_irq_handler: sp one word lower, the return point
     spilled there. virtio_irq_exit loads ra back from this word, so it
     is pinned, not existential. *)
  Definition asn_handler_ctx_irq_with {Σ : LCtx} (pinned : gset (Reg ty_xlenbits)) : Assertion Σ :=
    asn_regs_ptsto pinned ∗
    x2 ↦ term_val ty_xlenbits (bv.of_N frame_ra_addr) ∗
    (∃ "v", mscratch ↦ term_var "v") ∗
    term_val ty_xlenbits (bv.of_N frame_ra_addr) ↦ₘ
      term_val ty_word (bv.of_N button_block1_addr).

  (* While virtio_btn_handle_byte runs: additionally ra holds the loop
     tail, where its ret lands. *)
  Definition asn_handler_ctx_irq_call_with {Σ : LCtx} (pinned : gset (Reg ty_xlenbits)) : Assertion Σ :=
    asn_regs_ptsto pinned ∗
    x1 ↦ term_val ty_xlenbits (bv.of_N virtio_irq_tail_addr) ∗
    x2 ↦ term_val ty_xlenbits (bv.of_N frame_ra_addr) ∗
    (∃ "v", mscratch ↦ term_var "v") ∗
    term_val ty_xlenbits (bv.of_N frame_ra_addr) ↦ₘ
      term_val ty_word (bv.of_N button_block1_addr).

  (* After rr's mret: mscratch holds the stack top again -- the invariant
     the next trap relies on -- and no register is pinned. *)
  Definition asn_handler_ctx_exit {Σ} : Assertion Σ :=
    asn_regs_ptsto ∅ ∗
    mscratch ↦ term_val ty_xlenbits (bv.of_N kernel_stack_top_addr) ∗
    asn_frame_word frame_ra_addr.

  (* ---------------------------------------------------------------------- *)
  (* Shared pre- and postcondition builders                                 *)
  (* ---------------------------------------------------------------------- *)

  (* mstatus as the trap left it: MIE cleared by the trap, everything else
     whatever the trapped context had. A notation, so it elaborates in
     both the pre context (Σ__csrs ▻▻ ["a"]) and the post context. *)
  Local Notation term_mstatus_trap :=
    (term_record rmstatus
       [nenv term_var "mstatus_mpp"; term_var "mstatus_spp";
             term_var "mstatus_mpie"; term_var "mstatus_spie";
             term_val ty.bool false; term_var "mstatus_sie"]).

  (* What every handler block owns besides CSRs, registers and the iostate
     word: the PMP configuration init_block0 programmed, the stack frame,
     the rx_used_seen word and the IO trace invariant. *)
  Definition femtokernel_handler_common {Σ} : Assertion Σ :=
    asn_pmp_entries term_smode_pmpentries ∗
    asn_handler_frame ∗
    (∃ "v", term_val ty_xlenbits (bv.of_N rx_used_seen_addr) ↦ₘ term_var "v") ∗
    asn_mmio_trace_state_inv.

  Definition femtokernel_handler_csrs_pre
    : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits]) :=
    cur_privilege ↦ term_val ty_privilege Machine ∗
    mtvec ↦ term_val ty_xlenbits (bv.of_N handler_block0_addr) ∗
    mcause ↦ term_var "mcause" ∗
    mepc ↦ term_var "mepc" ∗
    mie ↦ term_var "mie" ∗ (∃ "v", mip ↦ term_var "v") ∗
    (∃ "v", mtval ↦ term_var "v") ∗
    mideleg ↦ term_var "mideleg" ∗ medeleg ↦ term_var "medeleg" ∗
    sepc ↦ term_var "sepc" ∗ scause ↦ term_var "scause" ∗
    sscratch ↦ term_var "sscratch" ∗ stvec ↦ term_var "stvec" ∗
    mstatus ↦ term_mstatus_trap.

  (* The post is parameterised over what a block may change: the privilege
     (rr's mret), mepc (the SBI and skip paths, forward_s_mode) and
     mstatus (forward_s_mode, rr). forward_s_mode also writes sepc and
     scause; its post is written out rather than parameterising the
     builder for one block. mip stays existential throughout: mtip sets
     STIP, sbi_time clears it, nobody reads it. *)
  Definition femtokernel_handler_csrs_post
    (priv : Term (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) ty_privilege)
    (epc  : Term (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) ty_xlenbits)
    (mst  : Term (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) ty_mstatus)
    : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) :=
    cur_privilege ↦ priv ∗
    mtvec ↦ term_val ty_xlenbits (bv.of_N handler_block0_addr) ∗
    mcause ↦ term_var "mcause" ∗
    mepc ↦ epc ∗
    mie ↦ term_var "mie" ∗ (∃ "v", mip ↦ term_var "v") ∗
    (∃ "v", mtval ↦ term_var "v") ∗
    mideleg ↦ term_var "mideleg" ∗ medeleg ↦ term_var "medeleg" ∗
    sepc ↦ term_var "sepc" ∗ scause ↦ term_var "scause" ∗
    sscratch ↦ term_var "sscratch" ∗ stvec ↦ term_var "stvec" ∗
    mstatus ↦ mst.

  Definition handler_pre_at (addr : N)
    (extra : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits]))
    : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits]) :=
    (term_var "a" = term_val ty_xlenbits (bv.of_N addr)) ∗
    femtokernel_handler_csrs_pre ∗
    femtokernel_handler_common ∗
    extra.

  Definition asn_an (next : N)
    : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) :=
    (term_var "an" = term_val ty_xlenbits (bv.of_N next)).

  (* A dispatch block ends at one of two places; which one is not stated
     (see the file comment). First the branch target, then the
     fall-through. *)
  Definition asn_an2 (taken fallthrough : N)
    : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) :=
    asn.or (asn_an taken) (asn_an fallthrough).

  Definition femtokernel_handler_post
    (dispatch : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]))
    (priv : Term (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) ty_privilege)
    (epc  : Term (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) ty_xlenbits)
    (mst  : Term (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) ty_mstatus)
    (extra : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]))
    : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) :=
    dispatch ∗
    femtokernel_handler_csrs_post priv epc mst ∗
    femtokernel_handler_common ∗
    extra.

  (* The common case: control moves on, no CSR changes. *)
  Definition handler_post_to (next : N)
    (extra : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]))
    : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) :=
    femtokernel_handler_post (asn_an next)
      (term_val ty_privilege Machine) (term_var "mepc") term_mstatus_trap extra.

  Definition handler_post_or (taken fallthrough : N)
    (extra : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]))
    : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]) :=
    femtokernel_handler_post (asn_an2 taken fallthrough)
      (term_val ty_privilege Machine) (term_var "mepc") term_mstatus_trap extra.

  (* ---------------------------------------------------------------------- *)
  (* Per-block pre- and postconditions                                      *)
  (* ---------------------------------------------------------------------- *)

  (* .femto_handler: entry and dispatch *)

  Example femtokernel_handler0_pre :=
    handler_pre_at handler_block0_addr (asn_handler_ctx_entry ∗ asn_iostate_idle).
  Example femtokernel_handler0_post :=
    handler_post_or isr_block0_addr handler_block1_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_handler1_pre :=
    handler_pre_at handler_block1_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_handler1_post :=
    handler_post_or sbi_ecall_block0_addr handler_block2_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* Which arm is taken depends on mtval, which the handler owns
     existentially (gap 1). *)
  Example femtokernel_handler2_pre :=
    handler_pre_at handler_block2_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_handler2_post :=
    handler_post_or update_mmio_addr handler_block3_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_handler3_pre :=
    handler_pre_at handler_block3_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_handler3_post :=
    handler_post_to skip_done_loop_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __isr: interrupt dispatch. isr_block0 reads BUTTON_INTERRUPT, a
     device register outside the protocol's ranges, so the read's event
     leaves the ghost state alone (IOdev). *)

  Example femtokernel_isr0_pre :=
    handler_pre_at isr_block0_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_isr0_post :=
    handler_post_or button_block0_addr isr_block1_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_isr1_pre :=
    handler_pre_at isr_block1_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_isr1_post :=
    handler_post_or mtip_addr isr_block2_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_isr2_pre :=
    handler_pre_at isr_block2_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_isr2_post :=
    handler_post_or forward_s_mode_addr isr_block3_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_isr3_pre :=
    handler_pre_at isr_block3_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_isr3_post :=
    handler_post_to unhandled_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __mtip: disarm the M timer (two CLINT stores, device memory), raise
     STIP. *)
  Example femtokernel_mtip_pre :=
    handler_pre_at mtip_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_mtip_post :=
    handler_post_to rr_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __forward_s_mode: emulate a trap into S-mode. sepc <- mepc,
     scause <- mcause, mstatus.MPP <- Supervisor, MPIE <- 1 (the rest of
     mstatus, MIE = 0 included, is preserved by the and/or/ori chain),
     and mepc <- stvec so rr's mret lands in the S-mode vector. *)
  Example femtokernel_fwd_pre :=
    handler_pre_at forward_s_mode_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_fwd_post :=
    (asn_an rr_addr) ∗
    cur_privilege ↦ term_val ty_privilege Machine ∗
    mtvec ↦ term_val ty_xlenbits (bv.of_N handler_block0_addr) ∗
    mcause ↦ term_var "mcause" ∗
    mepc ↦ term_var "stvec" ∗
    mie ↦ term_var "mie" ∗ (∃ "v", mip ↦ term_var "v") ∗
    (∃ "v", mtval ↦ term_var "v") ∗
    mideleg ↦ term_var "mideleg" ∗ medeleg ↦ term_var "medeleg" ∗
    sepc ↦ term_var "mepc" ∗ scause ↦ term_var "mcause" ∗
    sscratch ↦ term_var "sscratch" ∗ stvec ↦ term_var "stvec" ∗
    (* SPP goes through the bit encoding and back: Supervisor or User
       stay, Machine (unreachable, see stm_mstatus_to_bits) comes back as
       Supervisor. Nothing downstream needs which, so it is existential. *)
    (∃ "spp", mstatus ↦ term_record rmstatus
      [nenv term_val ty_privilege Supervisor; term_var "spp";
            term_val ty.bool true; term_var "mstatus_spie";
            term_val ty.bool false; term_var "mstatus_sie"]) ∗
    femtokernel_handler_common ∗
    asn_handler_ctx_main ∗ asn_iostate_idle.

  (* __sbi_ecall: skip the ecall, dispatch on the extension id in a7. *)

  Example femtokernel_sbi0_pre :=
    handler_pre_at sbi_ecall_block0_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbi0_post :=
    femtokernel_handler_post
      (asn_an2 sbi_time_block0_addr sbi_ecall_block1_addr)
      (term_val ty_privilege Machine)
      (term_var "mepc" +ᵇ term_val ty_xlenbits (bv.of_N 4))
      term_mstatus_trap
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_sbi1_pre :=
    handler_pre_at sbi_ecall_block1_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbi1_post :=
    handler_post_or sbi_srst_addr sbi_ecall_block2_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_sbi2_pre :=
    handler_pre_at sbi_ecall_block2_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbi2_post :=
    handler_post_to sbi_done_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_sbitime0_pre :=
    handler_pre_at sbi_time_block0_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbitime0_post :=
    handler_post_or sbi_notsup_addr sbi_time_block1_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* set_timer: three CLINT stores (device memory), clear STIP. Cut after
     the csrc mip (instruction 7): reading mip as symbolic bits costs ~40s
     by itself (see the init chain), and with the three instructions after
     it in the same VC the block took 150s. The cut resets the state to
     existentials; a0/a1 are not pinned, as nothing after the cut reads
     them before overwriting them. *)
  Definition sbitime1b_addr : N := Eval compute in (sbi_time_block1_addr + 4 * 7)%N.

  Example femtokernel_sbitime1_pre :=
    handler_pre_at sbi_time_block1_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbitime1a_post :=
    handler_post_to sbitime1b_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbitime1b_pre :=
    handler_pre_at sbitime1b_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbitime1_post :=
    handler_post_to sbi_done_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_sbinotsup_pre :=
    handler_pre_at sbi_notsup_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbinotsup_post :=
    handler_post_to sbi_done_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  Example femtokernel_sbisrst_pre :=
    handler_pre_at sbi_srst_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbisrst_post :=
    handler_post_or sbi_notsup_addr sbi_srst_loop_addr
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* The srst loop halts the machine: the block's only successor is
     itself. *)
  Example femtokernel_sbisrstloop_pre :=
    handler_pre_at sbi_srst_loop_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbisrstloop_post :=
    handler_post_to sbi_srst_loop_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __sbi_done: write the return values into the saved frame (slots 8
     and 9; existential, like every slot). *)
  Example femtokernel_sbidone_pre :=
    handler_pre_at sbi_done_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_sbidone_post :=
    handler_post_to rr_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __button and virtio_btn_irq_handler *)

  Example femtokernel_button0_pre :=
    handler_pre_at button_block0_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_button0_post :=
    handler_post_to virtio_irq_block0_addr (asn_handler_ctx_call ∗ asn_iostate_idle).

  (* virtio_btn_irq_handler, block 0: push ra, read and acknowledge
     BUTTON_INTERRUPT, read used.idx and rx_used_seen, t6 <- 0. The device
     accesses are all outside the protocol's ranges; rx_used_seen is kernel
     RAM owned by femtokernel_handler_common. No event is pending, so 0 is
     the accumulator of the state. *)
  Example femtokernel_virq0_pre :=
    handler_pre_at virtio_irq_block0_addr (asn_handler_ctx_call ∗ asn_iostate_idle).
  Example femtokernel_virq0_post :=
    handler_post_to virtio_irq_head_addr
      (asn_handler_ctx_irq_with {[x2; x31]} ∗ asn_iostate_acc).

  (* The loop over rx events. The counters t3/t4 stay existential: safety
     does not depend on them, and termination is not a per-block
     statement. t6 is the accumulator of the state throughout. *)
  Example femtokernel_virqhead_pre :=
    handler_pre_at virtio_irq_head_addr
      (asn_handler_ctx_irq_with {[x2; x31]} ∗ asn_iostate_acc).
  Example femtokernel_virqhead_post :=
    handler_post_or virtio_irq_exit_addr virtio_irq_body_addr
      (asn_handler_ctx_irq_with {[x2; x31]} ∗ asn_iostate_acc).

  (* The read of the event byte is the protocol's input event (IORbtn):
     the state records the byte's events. Which ones depends on the byte,
     and the decoder will tell t1, so the post is one case per decoder
     outcome. *)
  Example femtokernel_virqbody_pre :=
    handler_pre_at virtio_irq_body_addr
      (asn_handler_ctx_irq_with {[x2; x31]} ∗ asn_iostate_acc).
  Example femtokernel_virqbody_post :=
    handler_post_to handle_byte_block0_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x10]} ∗
       asn_iostate_byte (asn.or rx_r (asn.or rx_s rx_o))).

  (* t6 <- t6 | t1: the accumulator of the state again. *)
  Example femtokernel_virqtail_pre :=
    handler_pre_at virtio_irq_tail_addr
      (asn_handler_ctx_irq_with {[x2; x31; x6]} ∗ asn_iostate_tail).
  Example femtokernel_virqtail_post :=
    handler_post_to virtio_irq_head_addr
      (asn_handler_ctx_irq_with {[x2; x31]} ∗ asn_iostate_acc).

  (* Exit: store rx_used_seen, re-post the buffer (avail.idx lives in
     device memory), notify, t1 <- t6, pop ra from the pinned word and
     return to __button's continuation. *)
  Example femtokernel_virqexit_pre :=
    handler_pre_at virtio_irq_exit_addr
      (asn_handler_ctx_irq_with {[x2; x31]} ∗ asn_iostate_acc).
  Example femtokernel_virqexit_post :=
    handler_post_to button_block1_addr
      (asn_handler_ctx_main_with {[x2; x6]} ∗ asn_iostate_ret).

  (* virtio_btn_handle_byte: dispatch on the event byte, returns through
     the pinned ra with the byte's events in t1. Each branch keeps the case
     of the relation its condition selects; the "an" equations say which
     case goes where. *)

  Example femtokernel_hb0_pre :=
    handler_pre_at handle_byte_block0_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x10]} ∗
       asn_iostate_byte (asn.or rx_r (asn.or rx_s rx_o))).
  Example femtokernel_hb0_post :=
    handler_post_or handle_byte_is_r_addr handle_byte_block1_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x10]} ∗
       asn_iostate_byte
         (asn.or ((term_var "an" = term_val ty_xlenbits (bv.of_N handle_byte_is_r_addr)) ∗ rx_r)
                 ((term_var "an" = term_val ty_xlenbits (bv.of_N handle_byte_block1_addr)) ∗
                  asn.or rx_s rx_o))).

  Example femtokernel_hb1_pre :=
    handler_pre_at handle_byte_block1_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x10]} ∗
       asn_iostate_byte (asn.or rx_s rx_o)).
  Example femtokernel_hb1_post :=
    handler_post_or handle_byte_is_s_addr handle_byte_other_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x10]} ∗
       asn_iostate_byte
         (asn.or ((term_var "an" = term_val ty_xlenbits (bv.of_N handle_byte_is_s_addr)) ∗ rx_s)
                 ((term_var "an" = term_val ty_xlenbits (bv.of_N handle_byte_other_addr)) ∗ rx_o))).

  Example femtokernel_hbother_pre :=
    handler_pre_at handle_byte_other_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x10]} ∗ asn_iostate_byte rx_o).
  Example femtokernel_hbother_post :=
    handler_post_to virtio_irq_tail_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x6]} ∗ asn_iostate_tail).

  Example femtokernel_hbisr_pre :=
    handler_pre_at handle_byte_is_r_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x10]} ∗ asn_iostate_byte rx_r).
  Example femtokernel_hbisr_post :=
    handler_post_to virtio_irq_tail_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x6]} ∗ asn_iostate_tail).

  Example femtokernel_hbiss_pre :=
    handler_pre_at handle_byte_is_s_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x10]} ∗ asn_iostate_byte rx_s).
  Example femtokernel_hbiss_post :=
    handler_post_to virtio_irq_tail_addr
      (asn_handler_ctx_irq_call_with {[x1; x2; x31; x6]} ∗ asn_iostate_tail).

  (* __button, after the call: fold the accumulated events into the
     iostate word, claim and complete at the PLIC (device memory). The
     store of the new word is the kernel's decision, a write of the IO
     register: (old & ~reset) | stop on t1 is io_decide of the state
     (IOWreg), and the write clears the pending events. *)
  Example femtokernel_button1_pre :=
    handler_pre_at button_block1_addr
      (asn_handler_ctx_main_with {[x2; x6]} ∗ asn_iostate_ret).
  Example femtokernel_button1_post :=
    handler_post_to rr_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __update_mmio: the guarded LED write, the one block whose safety
     argument is the IO protocol. The write's value is a0 masked with
     ((iostate & 1) xor 1) << 5: if the word's low bit says stopped the
     value is zero (IOW0, any state), otherwise the register read says the
     ghost state is SGo and the write is IOW. Falls through into
     __skip_done. Reached when mtval names the LED word; the triple
     stands on its own. *)
  Example femtokernel_ummio_pre :=
    handler_pre_at update_mmio_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_ummio_post :=
    handler_post_to skip_done_loop_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __skip_done: advance mepc past the trapping instruction. The loop
     reads the parcel at mepc, which is a symbolic address: the block
     needs the halfword there and bounds placing it in adversary memory
     (that is where a delegated-then-undelegated S-mode fault's mepc
     points; the composition layer must establish this). t0 is pinned
     across the loop exit because skip_done_exit builds the new mepc from
     it.

     The parcel facts are a notation, like term_mstatus_trap, so they
     elaborate in both the pre and the post context. The %asn scopes are
     needed: below the top of an unannotated Example nothing opens
     asn_scope, and a bare <= falls through to Z.le. *)
  Local Notation asn_mepc_parcel :=
    ((term_val ty.int (Z.of_N adv_addr) <= term_unop uop.unsigned (term_var "mepc"))%asn ∗
     (term_unop uop.unsigned (term_var "mepc") + term_val ty.int 2%Z
        <= term_val ty.int (Z.of_N maxAddr))%asn ∗
     (∃ "k", term_unop uop.unsigned (term_var "mepc")
               = term_binop bop.times (term_val ty.int 2%Z) (term_var "k"))%asn ∗
     (∃ "w", asn.chunk (chunk_user (ptstomem 2) [term_var "mepc"; term_var "w"])))%asn.

  Example femtokernel_skiploop_pre :=
    handler_pre_at skip_done_loop_addr
      (asn_mepc_parcel ∗ asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_skiploop_post :=
    femtokernel_handler_post
      (asn_an2 skip_done_loop_addr skip_done_exit_addr)
      (term_val ty_privilege Machine) (term_var "mepc") term_mstatus_trap
      (asn_mepc_parcel ∗
       asn_regs_ptsto {[x2; x5]} ∗
       x2 ↦ term_val ty_xlenbits (bv.of_N frame_addr) ∗
       x5 ↦ (term_var "mepc" +ᵇ term_val ty_xlenbits (bv.of_N 2)) ∗
       (∃ "v", mscratch ↦ term_var "v") ∗
       asn_frame_word frame_ra_addr ∗ asn_iostate_idle).

  Example femtokernel_skipexit_pre :=
    handler_pre_at skip_done_exit_addr
      (asn_regs_ptsto {[x2; x5]} ∗
       x2 ↦ term_val ty_xlenbits (bv.of_N frame_addr) ∗
       x5 ↦ (term_var "mepc" +ᵇ term_val ty_xlenbits (bv.of_N 2)) ∗
       (∃ "v", mscratch ↦ term_var "v") ∗
       asn_frame_word frame_ra_addr ∗ asn_iostate_idle).
  Example femtokernel_skipexit_post :=
    femtokernel_handler_post (asn_an rr_addr)
      (term_val ty_privilege Machine)
      (term_var "mepc" +ᵇ term_val ty_xlenbits (bv.of_N 4))
      term_mstatus_trap
      (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __unhandled: halt. *)
  Example femtokernel_unhandled_pre :=
    handler_pre_at unhandled_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_unhandled_post :=
    handler_post_to unhandled_addr (asn_handler_ctx_main ∗ asn_iostate_idle).

  (* __rr: restore the frame, swap sp back -- which is what re-establishes
     mscratch = __kernel_stack_top for the next trap -- and mret. mret
     takes the privilege from mstatus.MPP and leaves MPP = User,
     MPIE = true, MIE = the old MPIE, exactly as in
     femtokernel_init_post. *)
  Example femtokernel_rr_pre :=
    handler_pre_at rr_addr (asn_handler_ctx_main ∗ asn_iostate_idle).
  Example femtokernel_rr_post :=
    femtokernel_handler_post
      (term_var "an" = term_var "mepc")%asn
      (term_var "mstatus_mpp")
      (term_var "mepc")
      (term_record rmstatus
         [nenv term_val ty_privilege User; term_var "mstatus_spp";
               term_val ty.bool true; term_var "mstatus_spie";
               term_var "mstatus_mpie"; term_var "mstatus_sie"])
      (asn_handler_ctx_exit ∗ asn_iostate_idle).

  (* ---------------------------------------------------------------------- *)
  (* Layer 1: one VC per block                                              *)
  (* ---------------------------------------------------------------------- *)

  (* The blocks, instantiated at their place in the layout. *)
  Definition femtokernel_handler0_gen :=
    femtokernel_handler_block0' handler_block0_addr isr_block0_addr.
  Definition femtokernel_handler1_gen :=
    femtokernel_handler_block1' handler_block1_addr sbi_ecall_block0_addr.
  Definition femtokernel_handler2_gen :=
    femtokernel_handler_block2' handler_block2_addr led_sim_addr update_mmio_addr.
  Definition femtokernel_handler3_gen :=
    femtokernel_handler_block3' handler_block3_addr skip_done_loop_addr.
  Definition femtokernel_isr0_gen :=
    femtokernel_isr_block0' isr_block0_addr button_block0_addr.
  Definition femtokernel_isr1_gen :=
    femtokernel_isr_block1' isr_block1_addr mtip_addr.
  Definition femtokernel_isr2_gen :=
    femtokernel_isr_block2' isr_block2_addr forward_s_mode_addr.
  Definition femtokernel_isr3_gen :=
    femtokernel_isr_block3' isr_block3_addr unhandled_addr.
  Definition femtokernel_mtip_gen :=
    femtokernel_mtip' mtip_addr rr_addr.
  Definition femtokernel_fwd_gen :=
    femtokernel_forward_s_mode' forward_s_mode_addr rr_addr.
  Definition femtokernel_sbi0_gen :=
    femtokernel_sbi_ecall_block0' sbi_ecall_block0_addr sbi_time_block0_addr.
  Definition femtokernel_sbi1_gen :=
    femtokernel_sbi_ecall_block1' sbi_ecall_block1_addr sbi_srst_addr.
  Definition femtokernel_sbi2_gen :=
    femtokernel_sbi_ecall_block2' sbi_ecall_block2_addr sbi_done_addr.
  Definition femtokernel_sbitime0_gen :=
    femtokernel_sbi_time_block0' sbi_time_block0_addr sbi_notsup_addr.
  Definition femtokernel_sbitime1_gen :=
    femtokernel_sbi_time_block1' sbi_time_block1_addr sbi_done_addr.
  Definition femtokernel_sbinotsup_gen :=
    femtokernel_sbi_notsup' sbi_notsup_addr sbi_done_addr.
  Definition femtokernel_sbisrst_gen :=
    femtokernel_sbi_srst' sbi_srst_addr sbi_notsup_addr.
  Definition femtokernel_sbisrstloop_gen :=
    femtokernel_sbi_srst_loop' sbi_srst_loop_addr.
  Definition femtokernel_sbidone_gen :=
    femtokernel_sbi_done' sbi_done_addr rr_addr.
  Definition femtokernel_button0_gen :=
    femtokernel_button_block0' button_block0_addr virtio_irq_block0_addr.
  Definition femtokernel_button1_gen :=
    femtokernel_button_block1' button_block1_addr iostate_addr rr_addr.
  Definition femtokernel_ummio_gen :=
    femtokernel_update_mmio' update_mmio_addr iostate_addr led_sim_addr.
  Definition femtokernel_skiploop_gen :=
    femtokernel_skip_done_loop' skip_done_loop_addr.
  Definition femtokernel_skipexit_gen :=
    femtokernel_skip_done_exit' skip_done_exit_addr rr_addr.
  Definition femtokernel_unhandled_gen :=
    femtokernel_unhandled' unhandled_addr.
  Definition femtokernel_rr_gen :=
    femtokernel_rr' rr_addr.
  Definition femtokernel_virq0_gen :=
    femtokernel_virtio_irq_block0' virtio_irq_block0_addr virtq_mem_addr rx_used_seen_addr.
  Definition femtokernel_virqhead_gen :=
    femtokernel_virtio_irq_loop_head' virtio_irq_head_addr virtio_irq_exit_addr.
  Definition femtokernel_virqbody_gen :=
    femtokernel_virtio_irq_loop_body' virtio_irq_body_addr rx_buf_addr handle_byte_block0_addr.
  Definition femtokernel_virqtail_gen :=
    femtokernel_virtio_irq_loop_tail' virtio_irq_tail_addr virtio_irq_head_addr.
  Definition femtokernel_virqexit_gen :=
    femtokernel_virtio_irq_exit' virtio_irq_exit_addr virtq_mem_addr rx_used_seen_addr.
  Definition femtokernel_hb0_gen :=
    femtokernel_handle_byte_block0' handle_byte_block0_addr handle_byte_is_r_addr.
  Definition femtokernel_hb1_gen :=
    femtokernel_handle_byte_block1' handle_byte_block1_addr handle_byte_is_s_addr.
  Definition femtokernel_hbother_gen :=
    femtokernel_handle_byte_other' handle_byte_other_addr.
  Definition femtokernel_hbisr_gen :=
    femtokernel_handle_byte_is_r' handle_byte_is_r_addr.
  Definition femtokernel_hbiss_gen :=
    femtokernel_handle_byte_is_s' handle_byte_is_s_addr.

  Definition vc__block (pre : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits]))
    (gen : Block)
    (post : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]))
    : 𝕊 [] :=
    postprocess2 (sannotated_block_verification_condition pre gen post wnil).

  (* For measuring, as in InitChain.v: the VC of the first n instructions
     of a block against a trivial post. Do not leave measurement goals in
     the file; each one re-runs on every pass. *)
  Definition vc__handler_prefix
    (pre : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits])) (gen : Block) (n : nat) : 𝕊 [] :=
    postprocess2 (sannotated_block_verification_condition
                    pre (firstn n gen) (term_var "an" = term_var "an")%asn wnil).

  Definition vc__femtohandler0   := vc__block femtokernel_handler0_pre femtokernel_handler0_gen femtokernel_handler0_post.
  Definition vc__femtohandler1   := vc__block femtokernel_handler1_pre femtokernel_handler1_gen femtokernel_handler1_post.
  Definition vc__femtohandler2   := vc__block femtokernel_handler2_pre femtokernel_handler2_gen femtokernel_handler2_post.
  Definition vc__femtohandler3   := vc__block femtokernel_handler3_pre femtokernel_handler3_gen femtokernel_handler3_post.
  Definition vc__femtoisr0       := vc__block femtokernel_isr0_pre femtokernel_isr0_gen femtokernel_isr0_post.
  Definition vc__femtoisr1       := vc__block femtokernel_isr1_pre femtokernel_isr1_gen femtokernel_isr1_post.
  Definition vc__femtoisr2       := vc__block femtokernel_isr2_pre femtokernel_isr2_gen femtokernel_isr2_post.
  Definition vc__femtoisr3       := vc__block femtokernel_isr3_pre femtokernel_isr3_gen femtokernel_isr3_post.
  Definition vc__femtomtip       := vc__block femtokernel_mtip_pre femtokernel_mtip_gen femtokernel_mtip_post.
  Definition vc__femtofwd        := vc__block femtokernel_fwd_pre femtokernel_fwd_gen femtokernel_fwd_post.
  Definition vc__femtosbi0       := vc__block femtokernel_sbi0_pre femtokernel_sbi0_gen femtokernel_sbi0_post.
  Definition vc__femtosbi1       := vc__block femtokernel_sbi1_pre femtokernel_sbi1_gen femtokernel_sbi1_post.
  Definition vc__femtosbi2       := vc__block femtokernel_sbi2_pre femtokernel_sbi2_gen femtokernel_sbi2_post.
  Definition vc__femtosbitime0   := vc__block femtokernel_sbitime0_pre femtokernel_sbitime0_gen femtokernel_sbitime0_post.
  Definition femtokernel_sbitime1a_gen := firstn 7 femtokernel_sbitime1_gen.
  Definition femtokernel_sbitime1b_gen := skipn 7 femtokernel_sbitime1_gen.

  (* The pieces cover the block exactly. *)
  Goal (femtokernel_sbitime1a_gen ++ femtokernel_sbitime1b_gen)%list = femtokernel_sbitime1_gen.
  Proof. now vm_compute. Qed.

  Definition vc__femtosbitime1a  := vc__block femtokernel_sbitime1_pre femtokernel_sbitime1a_gen femtokernel_sbitime1a_post.
  Definition vc__femtosbitime1b  := vc__block femtokernel_sbitime1b_pre femtokernel_sbitime1b_gen femtokernel_sbitime1_post.
  Definition vc__femtosbinotsup  := vc__block femtokernel_sbinotsup_pre femtokernel_sbinotsup_gen femtokernel_sbinotsup_post.
  Definition vc__femtosbisrst    := vc__block femtokernel_sbisrst_pre femtokernel_sbisrst_gen femtokernel_sbisrst_post.
  Definition vc__femtosbisrstloop := vc__block femtokernel_sbisrstloop_pre femtokernel_sbisrstloop_gen femtokernel_sbisrstloop_post.
  Definition vc__femtosbidone    := vc__block femtokernel_sbidone_pre femtokernel_sbidone_gen femtokernel_sbidone_post.
  Definition vc__femtobutton0    := vc__block femtokernel_button0_pre femtokernel_button0_gen femtokernel_button0_post.
  Definition vc__femtobutton1    := vc__block femtokernel_button1_pre femtokernel_button1_gen femtokernel_button1_post.
  Definition vc__femtoummio      := vc__block femtokernel_ummio_pre femtokernel_ummio_gen femtokernel_ummio_post.
  Definition vc__femtoskiploop   := vc__block femtokernel_skiploop_pre femtokernel_skiploop_gen femtokernel_skiploop_post.
  Definition vc__femtoskipexit   := vc__block femtokernel_skipexit_pre femtokernel_skipexit_gen femtokernel_skipexit_post.
  Definition vc__femtounhandled  := vc__block femtokernel_unhandled_pre femtokernel_unhandled_gen femtokernel_unhandled_post.
  Definition vc__femtorr         := vc__block femtokernel_rr_pre femtokernel_rr_gen femtokernel_rr_post.
  Definition vc__femtovirq0      := vc__block femtokernel_virq0_pre femtokernel_virq0_gen femtokernel_virq0_post.
  Definition vc__femtovirqhead   := vc__block femtokernel_virqhead_pre femtokernel_virqhead_gen femtokernel_virqhead_post.
  Definition vc__femtovirqbody   := vc__block femtokernel_virqbody_pre femtokernel_virqbody_gen femtokernel_virqbody_post.
  Definition vc__femtovirqtail   := vc__block femtokernel_virqtail_pre femtokernel_virqtail_gen femtokernel_virqtail_post.
  Definition vc__femtovirqexit   := vc__block femtokernel_virqexit_pre femtokernel_virqexit_gen femtokernel_virqexit_post.
  Definition vc__femtohb0        := vc__block femtokernel_hb0_pre femtokernel_hb0_gen femtokernel_hb0_post.
  Definition vc__femtohb1        := vc__block femtokernel_hb1_pre femtokernel_hb1_gen femtokernel_hb1_post.
  Definition vc__femtohbother    := vc__block femtokernel_hbother_pre femtokernel_hbother_gen femtokernel_hbother_post.
  Definition vc__femtohbisr      := vc__block femtokernel_hbisr_pre femtokernel_hbisr_gen femtokernel_hbisr_post.
  Definition vc__femtohbiss      := vc__block femtokernel_hbiss_pre femtokernel_hbiss_gen femtokernel_hbiss_post.

  (* skip_done_loop reads the parcel at the symbolic mepc in M-mode. Above
     adv_addr the entries are 10 [adv_start, kernel_ram_start),
     11 [kernel_ram_start, kernel_ram_private), 12 [.., adversary_ram_start)
     and 13 [.., ram_end), and above ram_end none. M-mode ignores the permissions of an unlocked
     entry, so the read is allowed unless it straddles one of those bounds
     (PMP_PartialMatch fails even in M-mode). The bounds are multiples of
     four, so an even address and a width of two rule that out. *)
  Lemma uleb_unsigned {n} (x y : bv n) :
    (x <=ᵘ? y) = Z.leb (bv.unsigned x) (bv.unsigned y).
  Proof.
    destruct (x <=ᵘ? y) eqn:E; symmetry.
    - apply Z.leb_le, bv.ule_iff_unsigned_le, bv.uleb_ule, E.
    - apply Z.leb_gt, bv.ult_iff_unsigned_lt, bv.uleb_ugt, E.
  Qed.

  Lemma ultb_unsigned {n} (x y : bv n) :
    (x <ᵘ? y) = Z.ltb (bv.unsigned x) (bv.unsigned y).
  Proof.
    destruct (x <ᵘ? y) eqn:E; symmetry.
    - apply Z.ltb_lt, bv.ult_iff_unsigned_lt, bv.ultb_ult, E.
    - apply Z.ltb_ge, bv.ule_iff_unsigned_le, bv.ultb_uge, E.
  Qed.

  Lemma smode_machine_access_above (a w : Val ty_xlenbits) (acc : Val ty_access_type) (k : Z) :
    (Z.of_N adv_addr <= bv.unsigned a)%Z ->
    bv.unsigned w = 2%Z ->
    (bv.unsigned a + 2 <= Z.of_N maxAddr)%Z ->
    bv.unsigned a = (2 * k)%Z ->
    Pmp_access a w smode_pmpentries Machine acc.
  Proof.
    intros Hlo Hw Hhi Hk.
    assert (Haw : bv.unsigned (a + w)%bv = (bv.unsigned a + 2)%Z).
    { rewrite <- bv.unsigned_add_small; first lia.
      rewrite Hw. enough (Z.of_N maxAddr < 2 ^ Z.of_nat xlenbits)%Z by lia.
      now vm_compute. }
    cbv [Pmp_access Gen_Pmp_access pmp_check_aux pmp_check_rec pmp_match_entry
         pmp_addr_range pmp_match_addr smode_pmpentries smode_cfg_rwx smode_cfg_rx
         smode_cfg_none default_pmpcfg_ent].
    cbn [A].
    rewrite ?uleb_unsigned. rewrite ?ultb_unsigned. rewrite ?Haw.
    clear Haw Hw.
    (* Name each closed bound and compute its value on the side; lia gets
       the values as equations, the goal keeps the names. *)
    repeat match goal with
           | |- context [bv.unsigned (pmp_bound ?x)] =>
               let b := fresh "b" in
               let Hb := fresh "Hb" in
               remember (bv.unsigned (pmp_bound x)) as b eqn:Hb;
               vm_compute in Hb
           end.
    assert (Hadv : Z.of_N adv_addr = 0x18000%Z) by now vm_compute.
    assert (Hmax : Z.of_N maxAddr = 0x24000%Z) by now vm_compute.
    rewrite Hadv in Hlo. rewrite Hmax in Hhi. clear Hadv Hmax.
    cbn [pmp_get_perms L].
    repeat (match goal with
            | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec x y)
            | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
            end; cbn [orb andb negb]; try (exfalso; lia)).
    all: destruct acc; reflexivity.
  Qed.

  (* First-attempt closer for the handler VCs, extending InitChain's
     solve_dev_chain with what the handler blocks add to the init chain:
     universally bound values and event hypotheses to introduce, pure
     facts from the precondition, picking an arm of a dispatch
     disjunction (or of the RAM/MMIO split of a store), and leftover
     bitvector equalities. Blocks that need more get their own script
     below. *)
  (* A read whose event overlaps none of the protocol's ranges left the
     state alone (Mmio_event_prot_dev): replace the state after it by the
     state before it, so that what is known about the state carries over. *)
  Ltac io_dev_subst :=
    match goal with
    | H : Mmio_event_prot _ _ _ ?s ?s' |- _ =>
        is_var s';
        let E := fresh "E" in
        assert (E : s = s') by (eapply Mmio_event_prot_dev; [ | exact H ]; now vm_compute);
        clear H; subst s'
    end.

  Ltac solve_handler_step :=
    first
      [ exact I
      | apply decide_withinMMIO_spec; now vm_compute
      | apply IOdev; [ now vm_compute | reflexivity ]
      | apply IOWreg; [ reflexivity | split; reflexivity | now vm_compute
                      | first [ apply bv2s_s2bv | now vm_compute ] ]
      | split
      | eexists
      | intro
      | io_dev_subst
      | assumption
      | bv_solve_Ltac.solveBvManual ].

  Ltac solve_handler :=
    repeat first
      [ progress solve_handler_step
      | solve [ left; repeat solve_handler_step ]
      | solve [ right; repeat solve_handler_step ] ].

  (* The three bits of a protocol state, one value each. *)
  Lemma bv3_cases (b : bv 3) :
    b = [bv 0] ∨ b = [bv 1] ∨ b = [bv 2] ∨ b = [bv 3] ∨
    b = [bv 4] ∨ b = [bv 5] ∨ b = [bv 6] ∨ b = [bv 7].
  Proof.
    pose proof (bv.bv_is_wf b) as Hw.
    change (bv.exp2 3) with 8%N in Hw.
    assert (bv.bin b = 0%N ∨ bv.bin b = 1%N ∨ bv.bin b = 2%N ∨ bv.bin b = 3%N ∨
              bv.bin b = 4%N ∨ bv.bin b = 5%N ∨ bv.bin b = 6%N ∨ bv.bin b = 7%N)%type as H by lia.
    destruct H as [H|[H|[H|[H|[H|[H|[H|H]]]]]]];
      [ left | do 1 right; left | do 2 right; left | do 3 right; left
      | do 4 right; left | do 5 right; left | do 6 right; left | do 7 right ];
      apply bv.bin_inj; exact H.
  Qed.

  (* A pure goal about one protocol state: try each value. *)
  Ltac enum_close :=
    match goal with
    | s : bv 3 |- _ =>
        is_var s;
        destruct (bv3_cases s) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
        vm_compute in *; first [ reflexivity | discriminate | solve [ exfalso; congruence ] ]
    end.

  (* The button path: dispatch relations nest disjunctions, and a branch
     the precondition's case rules out has contradictory hypotheses. *)
  Ltac solve_handler_vb :=
    repeat first
      [ progress solve_handler_step
      | reflexivity
      | solve [ exfalso; congruence ]
      | solve [ left; solve_handler_vb ]
      | solve [ right; solve_handler_vb ]
      | solve [ enum_close ] ].

  (* The sat proofs. Each follows one of three shapes, all established in
     InitChain.v and StopButtonUMode.v:
       - register/CSR-only blocks: vm_compute, then bitvector reasoning;
       - blocks touching device memory outside the protocol's ranges: the
         IOdev chain (button_block1 adds a register write, IOWreg);
       - update_mmio: the protocol argument for the LED write.
     The mip-reading blocks (mtip, sbi_time_block1) pay the same price
     the init chain measured for reading an existential interrupt
     register: the executor decodes nine symbolic booleans. Keep those
     VCs out of any merged block if they ever get split or joined. *)

  Lemma sat__femtohandler0 : safeE vc__femtohandler0.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtohandler1 : safeE vc__femtohandler1.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtohandler2 : safeE vc__femtohandler2.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtohandler3 : safeE vc__femtohandler3.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtoisr0 : safeE vc__femtoisr0.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtoisr1 : safeE vc__femtoisr1.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtoisr2 : safeE vc__femtoisr2.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtoisr3 : safeE vc__femtoisr3.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtomtip : safeE vc__femtomtip.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  (* forward_s_mode reads mstatus as bits, masks and sets MPP and MPIE,
     and writes it back; the VC relates the record fields through the
     bit-level chain. Case analysis on the symbolic fields reduces every
     branch to constants. *)
  Lemma sat__femtofwd : safeE vc__femtofwd.
  Proof. vm_compute. constructor; cbn. exact I. Qed.

  Lemma sat__femtosbi0 : safeE vc__femtosbi0.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbi1 : safeE vc__femtosbi1.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbi2 : safeE vc__femtosbi2.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbitime0 : safeE vc__femtosbitime0.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbitime1a : safeE vc__femtosbitime1a.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbitime1b : safeE vc__femtosbitime1b.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbinotsup : safeE vc__femtosbinotsup.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbisrst : safeE vc__femtosbisrst.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbisrstloop : safeE vc__femtosbisrstloop.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtosbidone : safeE vc__femtosbidone.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtobutton0 : safeE vc__femtobutton0.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  (* GVT's word load sign-extends by 0 bits: bv.sext' v 0 = bv.app v
     (if msb v then ones 0 else zero). Both branches are bv.nil, and
     app_nil_r states the result through an eq_rect on 32 = 32 + 0, which
     UIP on nat removes. *)
  Lemma sext'_32_0 (v : bv 32) : bv.sext' v 0 = v.
  Proof.
    unfold bv.sext'.
    replace (if bv.msb v then bv.ones 0 else bv.zero) with bv.nil
      by (destruct bv.msb; reflexivity).
    rewrite bv.app_nil_r.
    match goal with |- eq_rect _ _ _ _ ?e = _ => rewrite (Eqdep_dec.UIP_refl_nat _ e) end.
    reflexivity.
  Qed.


  (* The accumulator of a state, as term_acc computes it. *)
  Definition acc_bv (s : bv iostate_bits) : bv 32 :=
    bv.shiftl (bv.land (bv.zext s) (@bv.of_N 32 6)) (@bv.of_N 32 2).

  Lemma bin_zext_8_32 (v : bv 8) : bv.bin (bv.zext v : bv 32) = bv.bin v.
  Proof. exact (bv.bin_zext' (n := 24) v). Qed.

  Lemma zext_8_32_inj (v w : bv 8) : (bv.zext v : bv 32) = bv.zext w -> v = w.
  Proof.
    intros H. apply bv.bin_inj.
    rewrite <- (bin_zext_8_32 v), <- (bin_zext_8_32 w), H. reflexivity.
  Qed.

  (* Reading the event byte v in state s: one case per decoder outcome,
     with what the decoder's t1 or-ed into the old accumulator makes of
     it. *)
  Lemma rx_fold_cases (s : bv iostate_bits) (v : bv 8) :
    let s' : bv iostate_bits := s2bv (io_fold (bv2s s) v) in
    ((bv.zext v : bv 32) = [bv 0x72] ∧ bv.lor (acc_bv s) [bv 0x8] = acc_bv s') ∨
    ((bv.zext v : bv 32) = [bv 0x73] ∧ bv.lor (acc_bv s) [bv 0x10] = acc_bv s') ∨
    ((bv.zext v : bv 32) ≠ [bv 0x72] ∧ (bv.zext v : bv 32) ≠ [bv 0x73] ∧
     bv.lor (acc_bv s) [bv 0x18] = acc_bv s').
  Proof.
    cbv zeta.
    destruct (bv.eqb_spec v [bv 0x72]) as [->|H1].
    { left. split; [ reflexivity | ].
      destruct (bv3_cases s) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
        vm_compute; reflexivity. }
    destruct (bv.eqb_spec v [bv 0x73]) as [->|H2].
    { right; left. split; [ reflexivity | ].
      destruct (bv3_cases s) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
        vm_compute; reflexivity. }
    right; right.
    assert (Hseen : rx_seen v = (true, true)).
    { unfold rx_seen.
      destruct (N.eqb_spec (bv.bin v) byte_reset) as [E|_].
      { exfalso. apply H1, bv.bin_inj. exact E. }
      destruct (N.eqb_spec (bv.bin v) byte_stop) as [E|_].
      { exfalso. apply H2, bv.bin_inj. exact E. }
      reflexivity. }
    split; [ intros H; apply H1, zext_8_32_inj, H | ].
    split; [ intros H; apply H2, zext_8_32_inj, H | ].
    unfold io_fold. rewrite Hseen. cbn [fst snd].
    destruct (bv3_cases s) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
      vm_compute; reflexivity.
  Qed.

  (* The low bit of a word as a word. *)
  Lemma lsb_land1 (w : bv 32) : bv.land w [bv 1] = if bv.lsb w then [bv 1] else [bv 0].
  Proof.
    destruct (bv.view w) as [b r]. rewrite lsb_cons.
    change (@bv.mk 32 1 I) with (@bv.cons 31 true bv.zero).
    rewrite bv.land_cons. rewrite bv.land_zero_r.
    destruct b; reflexivity.
  Qed.

  (* The store of the new iostate word is a register write (IOWreg). The
     register read gives the old decision (Mmio_event_prot_reg_read); t1 is
     the accumulator of the state. The new word's low bit is then fixed by
     the low bit of the old word and the state: split on both, and the
     decision and io_decide compute. The PLIC accesses are IOdev. *)
  Lemma sat__femtobutton1 : safeE vc__femtobutton1.
  Proof.
    vm_compute. constructor; cbn.
    intros.
    match goal with
    | Hrd : Mmio_event_prot _ ?w IORead ?s0 ?s1 |- _ =>
        destruct (@Mmio_event_prot_reg_read _ _ _ Hrd) as [Hc Hs]; subst s1;
        rewrite ?sext'_32_0; rewrite ?lsb_land1;
        unfold decision_of_word in Hc end.
        change (@eq Decision (if @bv.lsb 32 v11 then SStop else SGo) (io_decision (bv2s v6))) in Hc.
        destruct (bv.lsb v11).
        all: destruct (bv3_cases v6) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]].
        all: vm_compute in Hc; try discriminate Hc.
        all: solve_handler_vb.
  Qed.


  (* The LED write. Ported from StopButtonUMode's sat__femtohandler_block2.
     The block reads the IO register first: Mmio_event_prot_reg_read turns
     the read's event into "the low bit of the word is the state, and the
     read left it alone". Then split on that bit. If it is set, the mask is
     zero, the stored value is zero and IOW0 applies in any state; if it is
     clear, the state is SGo and IOW applies. *)
  Lemma sat__femtoummio : safeE vc__femtoummio.
  Proof.
    vm_compute. constructor; cbn.
    repeat solve_handler_step.
    rewrite ?sext'_32_0.
    match goal with
    | Hrd : Mmio_event_prot _ ?w IORead ?s0 ?s1 |- _ =>
        destruct (@Mmio_event_prot_reg_read _ _ _ Hrd) as [Hc Hs]; subst s1;
        destruct (bv.view w) as [b r]
    end.
    unfold decision_of_word in Hc. rewrite lsb_cons in Hc.
    change (@bv.mk 32 1 I) with (@bv.cons 31 true bv.zero).
    rewrite bv.land_cons. rewrite bv.land_zero_r.
    unfold Mmio_event_prot.
    destruct b; cbn; cbn in Hc.
    - (* bit 0 set (stopped): the mask is 0, so the write is 0: IOW0, any state *)
      eapply IOW0; cbn.
      + reflexivity.
      + intros [Heq _]; vm_compute in Heq; discriminate Heq.
      + match goal with |- bv.land _ ?m = _ =>
                          replace m with (@bv.zero 32) by reflexivity; apply bv.land_zero_r end.
      + reflexivity.
    - (* bit 0 clear: the decision is SGo, and the state is idle, so it is
         io_idle SGo: IOW *)
      eapply IOW; cbn.
      + reflexivity.
      + intros [Heq _]; vm_compute in Heq; discriminate Heq.
      + lia.
      + match goal with |- context [bv.bin ?x] =>
                          is_var x; destruct (bv3_cases x) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]
        end;
        vm_compute in Hc; try discriminate Hc;
        try match goal with H : _ = bv.land _ [bv 0x6] |- _ =>
                              vm_compute in H; discriminate H end;
        vm_compute; reflexivity.
      + first [ reflexivity | apply bv2s_s2bv ].
    - match goal with Hrd : Mmio_event_prot _ _ IORead ?s0 ?s1 |- _ =>
                        destruct (@Mmio_event_prot_reg_read _ _ _ Hrd) as [_ ->]
      end; assumption.
  Qed.

  (* The VC: the parcel read is either MMIO (impossible, v >= adv_addr) or
     RAM. The RAM side holds the PMP check, which the solver has unfolded
     against the concrete entries, and the loop continuation. *)
  Ltac pmp_walk :=
    repeat first
      [ exact I | reflexivity | progress split | lia
      | solve [ left; pmp_walk ] | solve [ right; pmp_walk ] ].

  Lemma sat__femtoskiploop : safeE vc__femtoskiploop.
  Proof.
    vm_compute. constructor; cbn.
    intros v ? ? ? ? ? ? ? k w b ? ? Hlo Hhi Hk.
    right. split; [ lia | ]. split.
    - (* PMP: entries as unsigned comparisons, a + 2 without overflow *)
      assert (Hv2 : bv.unsigned (v + [bv 0x2])%bv = (bv.unsigned v + 2)%Z).
      { rewrite <- bv.unsigned_add_small; [ reflexivity | ].
        change (bv.unsigned [bv[32] 0x2]) with 2%Z.
        change (2 ^ Z.of_nat 32)%Z with 4294967296%Z. lia. }
      setoid_rewrite bv.ule_iff_unsigned_le.
      setoid_rewrite bv.ult_iff_unsigned_lt.
      rewrite Hv2.
      (* the bounds as equations, as in smode_machine_access_above *)
      repeat match goal with
             | |- context [bv.unsigned ?c] =>
                 tryif is_var c then fail else
                 let x := fresh "x" in let Hx := fresh "Hx" in
                 remember (bv.unsigned c) as x eqn:Hx; vm_compute in Hx
             end.

      subst.
      destruct (Z.lt_ge_cases (bv.unsigned v) 0x1c000);
        [ | destruct (Z.lt_ge_cases (bv.unsigned v) 0x20000) ];
        pmp_walk.
     (* loop continuation: mepc is still even *)
      - intros.
      split; intros; exists k; (split; [ exact Hk | exact I ]).
  Qed.

  Lemma sat__femtoskipexit : safeE vc__femtoskipexit.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtounhandled : safeE vc__femtounhandled.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  (* mret: cur_privilege <- mstatus.MPP, MPP <- User, MPIE <- true,
     MIE <- the old MPIE; the swap before it restores mscratch to the
     stack top. If a field does not match, the remaining goal names
     it. *)
  Lemma sat__femtorr : safeE vc__femtorr.
  Proof. vm_compute. constructor; cbn. solve_handler. Qed.

  Lemma sat__femtovirq0 : safeE vc__femtovirq0.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  Lemma sat__femtovirqhead : safeE vc__femtovirqhead.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  (* The read of the event byte is IORbtn: the state after it is io_fold
     of the state before (Mmio_event_prot_rx_read), and rx_fold_cases picks
     the case of the post's relation. *)
  Lemma sat__femtovirqbody : safeE vc__femtovirqbody.
  Proof.
    vm_compute. constructor; cbn. intros.
    match goal with
    | He : Mmio_event_prot _ ?v IORead ?s ?s' |- _ =>
        pose proof (@Mmio_event_prot_rx_read v s s' He) as Hs'; subst s';
        destruct (rx_fold_cases s v) as [[Ha Hb]|[[Ha Hb]|[Ha [Hb Hc]]]]
    end;
    [ left | right; left | right; right ];
    repeat split;
    first [ exact I
          | symmetry; assumption
          | assumption
          | intros E; apply Ha; symmetry; exact E
          | intros E; apply Hb; symmetry; exact E ].
  Qed.

  Lemma sat__femtovirqtail : safeE vc__femtovirqtail.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  Lemma sat__femtovirqexit : safeE vc__femtovirqexit.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  Lemma sat__femtohb0 : safeE vc__femtohb0.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  Lemma sat__femtohb1 : safeE vc__femtohb1.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  Lemma sat__femtohbother : safeE vc__femtohbother.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  Lemma sat__femtohbisr : safeE vc__femtohbisr.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  Lemma sat__femtohbiss : safeE vc__femtohbiss.
  Proof. vm_compute. constructor; cbn. solve_handler_vb. Qed.

  (* ---------------------------------------------------------------------- *)
  (* Layer 2: one Hoare triple per block                                    *)
  (* ---------------------------------------------------------------------- *)

  Section WithEnvNotations.
    Import env.notations.

    (* As in StopButtonUMode.v: the pre- and postconditions live over
       Σ__csrs, so a contract is a triple for every valuation of the CSRs
       the handler saves and restores. The composition layer instantiates
       the valuation per path (e.g. rr with MPP = Supervisor on the
       forward_s_mode path). *)
    Definition contract_femtohandler_builder `{sailGS Σ, iostateG IOState Σ}
      (PRE : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits]))
      (b : Block)
      (POST : Assertion (Σ__csrs ▻▻ ["a" :: ty_xlenbits; "an" :: ty_xlenbits]))
      : Val ty_xlenbits -> CSRVals -> iProp Σ :=
      fun a csrs =>
        let ι__csrs := CSRVals_Valuation csrs in
        semTripleBlock
          (λ a, asn.interpret PRE ι__csrs.["a" ∷ ty_xlenbits ↦ a])
          a (filter_AST b)
          (λ a an, asn.interpret POST ι__csrs.["a" ∷ ty_xlenbits ↦ a].["an" ∷ ty_xlenbits ↦ an]).

    Definition contract_femtohandler0 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_handler0_pre femtokernel_handler0_gen femtokernel_handler0_post.
    Definition contract_femtohandler1 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_handler1_pre femtokernel_handler1_gen femtokernel_handler1_post.
    Definition contract_femtohandler2 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_handler2_pre femtokernel_handler2_gen femtokernel_handler2_post.
    Definition contract_femtohandler3 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_handler3_pre femtokernel_handler3_gen femtokernel_handler3_post.
    Definition contract_femtoisr0 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_isr0_pre femtokernel_isr0_gen femtokernel_isr0_post.
    Definition contract_femtoisr1 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_isr1_pre femtokernel_isr1_gen femtokernel_isr1_post.
    Definition contract_femtoisr2 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_isr2_pre femtokernel_isr2_gen femtokernel_isr2_post.
    Definition contract_femtoisr3 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_isr3_pre femtokernel_isr3_gen femtokernel_isr3_post.
    Definition contract_femtomtip `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_mtip_pre femtokernel_mtip_gen femtokernel_mtip_post.
    Definition contract_femtofwd `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_fwd_pre femtokernel_fwd_gen femtokernel_fwd_post.
    Definition contract_femtosbi0 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbi0_pre femtokernel_sbi0_gen femtokernel_sbi0_post.
    Definition contract_femtosbi1 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbi1_pre femtokernel_sbi1_gen femtokernel_sbi1_post.
    Definition contract_femtosbi2 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbi2_pre femtokernel_sbi2_gen femtokernel_sbi2_post.
    Definition contract_femtosbitime0 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbitime0_pre femtokernel_sbitime0_gen femtokernel_sbitime0_post.
    Definition contract_femtosbitime1a `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbitime1_pre femtokernel_sbitime1a_gen femtokernel_sbitime1a_post.
    Definition contract_femtosbitime1b `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbitime1b_pre femtokernel_sbitime1b_gen femtokernel_sbitime1_post.
    Definition contract_femtosbinotsup `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbinotsup_pre femtokernel_sbinotsup_gen femtokernel_sbinotsup_post.
    Definition contract_femtosbisrst `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbisrst_pre femtokernel_sbisrst_gen femtokernel_sbisrst_post.
    Definition contract_femtosbisrstloop `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbisrstloop_pre femtokernel_sbisrstloop_gen femtokernel_sbisrstloop_post.
    Definition contract_femtosbidone `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_sbidone_pre femtokernel_sbidone_gen femtokernel_sbidone_post.
    Definition contract_femtobutton0 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_button0_pre femtokernel_button0_gen femtokernel_button0_post.
    Definition contract_femtobutton1 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_button1_pre femtokernel_button1_gen femtokernel_button1_post.
    Definition contract_femtoummio `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_ummio_pre femtokernel_ummio_gen femtokernel_ummio_post.
    Definition contract_femtoskiploop `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_skiploop_pre femtokernel_skiploop_gen femtokernel_skiploop_post.
    Definition contract_femtoskipexit `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_skipexit_pre femtokernel_skipexit_gen femtokernel_skipexit_post.
    Definition contract_femtounhandled `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_unhandled_pre femtokernel_unhandled_gen femtokernel_unhandled_post.
    Definition contract_femtorr `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_rr_pre femtokernel_rr_gen femtokernel_rr_post.
    Definition contract_femtovirq0 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_virq0_pre femtokernel_virq0_gen femtokernel_virq0_post.
    Definition contract_femtovirqhead `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_virqhead_pre femtokernel_virqhead_gen femtokernel_virqhead_post.
    Definition contract_femtovirqbody `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_virqbody_pre femtokernel_virqbody_gen femtokernel_virqbody_post.
    Definition contract_femtovirqtail `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_virqtail_pre femtokernel_virqtail_gen femtokernel_virqtail_post.
    Definition contract_femtovirqexit `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_virqexit_pre femtokernel_virqexit_gen femtokernel_virqexit_post.
    Definition contract_femtohb0 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_hb0_pre femtokernel_hb0_gen femtokernel_hb0_post.
    Definition contract_femtohb1 `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_hb1_pre femtokernel_hb1_gen femtokernel_hb1_post.
    Definition contract_femtohbother `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_hbother_pre femtokernel_hbother_gen femtokernel_hbother_post.
    Definition contract_femtohbisr `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_hbisr_pre femtokernel_hbisr_gen femtokernel_hbisr_post.
    Definition contract_femtohbiss `{sailGS Σ, iostateG IOState Σ} :=
      contract_femtohandler_builder femtokernel_hbiss_pre femtokernel_hbiss_gen femtokernel_hbiss_post.

    Local Strategy expand
      [vc__block
         vc__femtohandler0 vc__femtohandler1 vc__femtohandler2 vc__femtohandler3
         vc__femtoisr0 vc__femtoisr1 vc__femtoisr2 vc__femtoisr3
         vc__femtomtip vc__femtofwd vc__femtosbi0 vc__femtosbi1 vc__femtosbi2
         vc__femtosbitime0 vc__femtosbitime1a vc__femtosbitime1b vc__femtosbinotsup
         vc__femtosbisrst vc__femtosbisrstloop vc__femtosbidone
         vc__femtobutton0 vc__femtobutton1 vc__femtoummio
         vc__femtoskiploop vc__femtoskipexit vc__femtounhandled vc__femtorr
         vc__femtovirq0 vc__femtovirqhead vc__femtovirqbody vc__femtovirqtail vc__femtovirqexit
         vc__femtohb0 vc__femtohb1 vc__femtohbother vc__femtohbisr vc__femtohbiss].

    Lemma contract_femtohandler0_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohandler0 a csrs.
    Proof.
      unfold contract_femtohandler0. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohandler0.
    Qed.

    Lemma contract_femtohandler1_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohandler1 a csrs.
    Proof.
      unfold contract_femtohandler1. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohandler1.
    Qed.

    Lemma contract_femtohandler2_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohandler2 a csrs.
    Proof.
      unfold contract_femtohandler2. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohandler2.
    Qed.

    Lemma contract_femtohandler3_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohandler3 a csrs.
    Proof.
      unfold contract_femtohandler3. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohandler3.
    Qed.

    Lemma contract_femtoisr0_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtoisr0 a csrs.
    Proof.
      unfold contract_femtoisr0. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtoisr0.
    Qed.

    Lemma contract_femtoisr1_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtoisr1 a csrs.
    Proof.
      unfold contract_femtoisr1. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtoisr1.
    Qed.

    Lemma contract_femtoisr2_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtoisr2 a csrs.
    Proof.
      unfold contract_femtoisr2. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtoisr2.
    Qed.

    Lemma contract_femtoisr3_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtoisr3 a csrs.
    Proof.
      unfold contract_femtoisr3. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtoisr3.
    Qed.

    Lemma contract_femtomtip_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtomtip a csrs.
    Proof.
      unfold contract_femtomtip. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtomtip.
    Qed.

    Lemma contract_femtofwd_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtofwd a csrs.
    Proof.
      unfold contract_femtofwd. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtofwd.
    Qed.

    Lemma contract_femtosbi0_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbi0 a csrs.
    Proof.
      unfold contract_femtosbi0. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbi0.
    Qed.

    Lemma contract_femtosbi1_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbi1 a csrs.
    Proof.
      unfold contract_femtosbi1. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbi1.
    Qed.

    Lemma contract_femtosbi2_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbi2 a csrs.
    Proof.
      unfold contract_femtosbi2. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbi2.
    Qed.

    Lemma contract_femtosbitime0_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbitime0 a csrs.
    Proof.
      unfold contract_femtosbitime0. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbitime0.
    Qed.

    Lemma contract_femtosbitime1a_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbitime1a a csrs.
    Proof.
      unfold contract_femtosbitime1a. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbitime1a.
    Qed.

    Lemma contract_femtosbitime1b_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbitime1b a csrs.
    Proof.
      unfold contract_femtosbitime1b. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbitime1b.
    Qed.

    Lemma contract_femtosbinotsup_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbinotsup a csrs.
    Proof.
      unfold contract_femtosbinotsup. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbinotsup.
    Qed.

    Lemma contract_femtosbisrst_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbisrst a csrs.
    Proof.
      unfold contract_femtosbisrst. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbisrst.
    Qed.

    Lemma contract_femtosbisrstloop_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbisrstloop a csrs.
    Proof.
      unfold contract_femtosbisrstloop. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbisrstloop.
    Qed.

    Lemma contract_femtosbidone_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtosbidone a csrs.
    Proof.
      unfold contract_femtosbidone. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtosbidone.
    Qed.

    Lemma contract_femtobutton0_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtobutton0 a csrs.
    Proof.
      unfold contract_femtobutton0. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtobutton0.
    Qed.

    Lemma contract_femtobutton1_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtobutton1 a csrs.
    Proof.
      unfold contract_femtobutton1. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtobutton1.
    Qed.

    Lemma contract_femtoummio_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtoummio a csrs.
    Proof.
      unfold contract_femtoummio. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtoummio.
    Qed.

    Lemma contract_femtoskiploop_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtoskiploop a csrs.
    Proof.
      unfold contract_femtoskiploop. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtoskiploop.
    Qed.

    Lemma contract_femtoskipexit_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtoskipexit a csrs.
    Proof.
      unfold contract_femtoskipexit. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtoskipexit.
    Qed.

    Lemma contract_femtounhandled_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtounhandled a csrs.
    Proof.
      unfold contract_femtounhandled. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtounhandled.
    Qed.

    Lemma contract_femtorr_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtorr a csrs.
    Proof.
      unfold contract_femtorr. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtorr.
    Qed.

    Lemma contract_femtovirq0_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtovirq0 a csrs.
    Proof.
      unfold contract_femtovirq0. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtovirq0.
    Qed.

    Lemma contract_femtovirqhead_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtovirqhead a csrs.
    Proof.
      unfold contract_femtovirqhead. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtovirqhead.
    Qed.

    Lemma contract_femtovirqbody_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtovirqbody a csrs.
    Proof.
      unfold contract_femtovirqbody. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtovirqbody.
    Qed.

    Lemma contract_femtovirqtail_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtovirqtail a csrs.
    Proof.
      unfold contract_femtovirqtail. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtovirqtail.
    Qed.

    Lemma contract_femtovirqexit_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtovirqexit a csrs.
    Proof.
      unfold contract_femtovirqexit. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtovirqexit.
    Qed.

    Lemma contract_femtohb0_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohb0 a csrs.
    Proof.
      unfold contract_femtohb0. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohb0.
    Qed.

    Lemma contract_femtohb1_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohb1 a csrs.
    Proof.
      unfold contract_femtohb1. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohb1.
    Qed.

    Lemma contract_femtohbother_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohbother a csrs.
    Proof.
      unfold contract_femtohbother. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohbother.
    Qed.

    Lemma contract_femtohbisr_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohbisr a csrs.
    Proof.
      unfold contract_femtohbisr. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohbisr.
    Qed.

    Lemma contract_femtohbiss_verified : ∀ `{sailGS Σ, iostateG IOState Σ} a csrs,
        ⊢ contract_femtohbiss a csrs.
    Proof.
      unfold contract_femtohbiss. iIntros (Σ sg ioG a csrs).
      iApply (sound_sannotated_block_verification_condition lemSemBlockVerif).
      exact sat__femtohbiss.
    Qed.

  End WithEnvNotations.

End Handler.
