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
     Classes.Morphisms_Prop
     ZArith.ZArith
     Lists.List
     micromega.Lia
     Strings.String.
From Equations Require Import
     Equations.
From Katamaran Require Import
     Iris.Instance
     Iris.Base
     Notations
     Semantics
     Bitvector
     Refinement.Monads
     Sep.Hoare
     Symbolic.Propositions
     Symbolic.Solver
     Symbolic.Worlds
     MicroSail.ShallowExecutor
     MicroSail.ShallowSoundness
     MicroSail.SymbolicExecutor
     MicroSail.RefineExecutor
     MicroSail.Soundness
     RiscvPmp.Model
     RiscvPmp.BlockVer.Spec
     RiscvPmp.IrisModel
     RiscvPmp.IrisInstance
     RiscvPmp.Machine
     RiscvPmp.Logic
     RiscvPmp.trace
     RiscvPmp.Sig.
From iris.base_logic Require lib.gen_heap lib.iprop invariants.
From iris.bi Require interface big_op.
From iris.algebra Require dfrac.
From iris.program_logic Require weakestpre adequacy.
From iris.proofmode Require string_ident proofmode.
From stdpp Require namespaces.

Import RiscvPmpProgram.

Set Implicit Arguments.
Import ctx.resolution.
Import ctx.notations.
Import env.notations.
Import ListNotations.
Open Scope string_scope.
Open Scope ctx_scope.
Open Scope Z_scope.

Module RiscvPmpBlockVerifPartialVerifier
  (LOR : LeftOrRight)
  (Import RVPCOM : RiscvPmpIrisBaseCommon)
  (Import RVPBASE : RiscvPmpIrisBase LOR RVPCOM)
  (Import RVPPRED : RiscvPmpIrisInstancePredicates LOR RVPCOM RVPBASE)
  (Import RVPINST : RiscvPmpIrisInstance LOR RVPCOM RVPBASE RVPPRED)
  (Import RVPCONTR : RiscvPmpIrisInstanceWithContracts LOR RVPCOM RVPBASE RVPPRED RVPINST).

  Section BlockVerificationDerived.

    Import RiscvPmpExecutor.

    Import RiscvPmpShallowExec.

    Import RiscvPmpBlockVerifSpec.

    Definition safeE {Σ} : 𝕊 Σ -> Prop :=
      fun P => VerificationConditionWithErasure (Erasure.erase_symprop P).

    Definition safeE_safe (p : 𝕊 wnil) (ι : Valuation wnil) : safeE p -> SymProp.safe p [].
    Proof.
      unfold safeE.
      destruct 1 as [H].
      now apply Erasure.erase_safe'.
    Qed.

    Section Symbolic.

      Import ModalNotations.
      Import SStoreT (evalStoreT).
      Import SHeapSpecM SHeapSpecM.notations.
      Import asn.notations.

      Section Generic.

      Context {M : TYPE -> TYPE} {sm : SHeapSpecM M}.

      Definition exec_instruction_prologue (i : AST) :
        Assertion (["a"∷ty_xlenbits])%ctx :=
        pc     ↦ term_var "a" ∗
        asn.chunk (chunk_user ptstoinstr [term_var "a"; term_val ty_ast i]) ∗
        asn.exist "an" ty_xlenbits (nextpc ↦ term_var "an").

      Definition exec_instruction_epilogue (i : AST) :
        Assertion ["a":: ty_xlenbits; "an":: ty_xlenbits]%ctx :=
        pc     ↦ term_var "an" ∗
        asn.chunk (chunk_user ptstoinstr [term_var "a"; term_val ty_ast i]) ∗
        nextpc ↦ term_var "an".

      (* inputs:
       * - i: instruction to be executed
       * - a: term representing current pc value.
       * output: term representing nextpc value after executing the instruction.
       *)
      Definition sexec_instruction (i : AST) :
        ⊢ STerm ty_xlenbits -> M (STerm ty_xlenbits) :=
        let inline_fuel := 10%nat in
        fun _ a =>
          ⟨ θ1 ⟩ _  <- produce
                         (exec_instruction_prologue i)
                         [env].["a"∷_ ↦ a] ;;
          ⟨ θ2 ⟩ _  <- evalStoreT (sexec default_config inline_fuel (FunDef loop_body) _) [env] ;;
          ⟨ θ3 ⟩ na <- angelic None _ ;;
          let a3 := persist__term a (θ1 ∘ θ2 ∘ θ3) in
          ⟨ θ4 ⟩ _  <- consume
                         (exec_instruction_epilogue i)
                         [env].["a"∷_ ↦ a3].["an"∷_ ↦ na] ;;
          pure (persist__term na θ4).

      (* inputs:
       * - b : list of instructions to be executed
       * - ainstr: term representing pc value at which the next instruction can be found in memory
       * - apc: term representing pc value after executing previous instruction
       * output: term representing nextpc value after executing the sequence of instructions.
       *
       * This definition passes around code addresses in a clever way to simplify the recursive definition.
       * While symbolically executing the list of instructions, ainstr will be incremented by 4 at every step, while ainstr is obtained from the execution of the instruction.
       * As long as the list of instructions is non-empty (i.e. we don't reach the end of the block), we require that ainstr and apc are the same (i.e. the previous instruction did not jump).
       * If b is empty, then we simply return apc.
       *)
      Fixpoint sexec_block_addr (b : list AST) :
        ⊢ STerm ty_xlenbits -> STerm ty_xlenbits -> M (STerm ty_xlenbits) :=
        fun _ ainstr apc =>
          match b with
          | nil       => pure apc
          | cons i b' =>
              ⟨ θ1 ⟩ _    <- assert_formula (fun _ => amsg.empty)
                               (formula_relop bop.eq ainstr apc) ;;
              ⟨ θ2 ⟩ apc' <- sexec_instruction i (persist__term apc θ1) ;;
              sexec_block_addr b'
                (term_binop bop.bvadd
                   (persist__term ainstr (θ1 ∘ θ2))
                   (term_val ty_word bv_instrsize))
                apc'
          end.

      (* Apply symbolic execution to verify a Hoare triple for a block of instructions.
       * The precondition can mention the address a where the block is loaded.
       * The postcondition can additionally mention the address an where the pc points after execution.
       *)
      Definition sexec_triple_addr {Σ : LCtx}
        (req : Assertion (Σ ▻ ("a"::ty_xlenbits))) (b : list AST)
        (ens : Assertion (Σ ▻ ("a"::ty_xlenbits) ▻ ("an"::ty_xlenbits))) :
        ⊢ M Unit :=
        fun w =>
          ⟨ θ0 ⟩ δ <- demonic_ctx id Σ ;;
          ⟨ θ1 ⟩ a <- demonic (Some "a") _ ;;
          let δ1 := nenv.snoc (persist ( A:= Sub Σ) δ θ1) _ a in
          ⟨ θ2 ⟩ _ <- produce req δ1 ;;
          let a2 := persist__term a θ2 in
          ⟨ θ3 ⟩ na <- sexec_block_addr b a2 a2 ;;
          let δ3 := persist δ1 (θ2 ∘ θ3) in
          consume ens δ3.["an"∷ty_xlenbits ↦ na].

      End Generic.

      Definition sblock_verification_condition {Σ : LCtx}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AST)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : ⊢ 𝕊 :=
        fun w =>
          (* SHeapSpec does not perform a leakcheck. We could include one here. *)
          SHeapSpec.run (sexec_triple_addr (M := SHeapSpec) req b ens w).

    End Symbolic.

    Section Shallow.

      Import CStoreT (evalStoreT).
      Import CHeapSpecM CHeapSpecM.notations.

      Section Generic.

      Context {M : Type -> Type} {cm : CHeapSpecM M}.

      Definition cexec_instruction (i : AST) :
        Val ty_xlenbits -> M (Val ty_xlenbits) :=
        let inline_fuel := 10%nat in
        fun a =>
          _ <- produce
                 (exec_instruction_prologue i)
                 [env].["a"∷_ ↦ a] ;;
          _ <- evalStoreT (cexec default_config inline_fuel (FunDef loop_body)) [env] ;;
          na <- angelic _ ;;
          _ <- consume
                 (exec_instruction_epilogue i)
                 [env].["a"∷ty_xlenbits ↦ a].["an"∷_ ↦ na] ;;
          pure na.

      Fixpoint cexec_block_addr (b : list AST) :
        Val ty_xlenbits -> Val ty_xlenbits -> M (Val ty_xlenbits) :=
        fun ainstr apc =>
          match b with
          | nil       => pure apc
          | cons i b' =>
              _ <- assert_formula (ainstr = apc) ;;
              apc' <- cexec_instruction i apc ;;
              cexec_block_addr b' (bv.add ainstr bv_instrsize) apc'
          end.

      Definition cexec_triple_addr {Σ : LCtx}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AST)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) :
        M unit :=
        lenv <- demonic_ctx Σ ;;
        a    <- demonic _ ;;
        _    <- produce req lenv.["a"∷ty_xlenbits ↦ a]  ;;
        na   <- cexec_block_addr b a a ;;
        consume ens lenv.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ na].

      Import (hints) CStoreT.

      Context {RM : forall {A}, relation A -> relation (M A)} {mm : MHeapSpecM M (@RM)}.

      #[export] Instance mon_cexec_instruction {i a} :
        Proper (RM eq) (cexec_instruction i a).
      Proof. unfold cexec_instruction. solve_monotonic. Qed.

      #[export] Instance mon_cexec_block_addr {instrs ainstr apc} :
        Proper (RM eq) (cexec_block_addr instrs ainstr apc).
      Proof. revert ainstr apc. induction instrs; cbn [cexec_block_addr]; solve_monotonic. Qed.

      End Generic.

      Definition cblock_verification_condition {Σ : LCtx}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AST)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : Prop :=
        (* CHeapSpec.run does not perform a leakcheck. We could include one here. *)
        CHeapSpec.run (cexec_triple_addr (M := CHeapSpec) req b ens).

    End Shallow.

    Section Relational.

      Import iris.proofmode.proofmode logicalrelation logicalrelation.notations.
      Import RiscvPmpSymbolicSoundness.
      Import RiscvPmpShallowSoundness.
      Import StoreT.
      Import (hints) HeapSpec.

      Section Generic.

      Context {MT : TYPE -> TYPE} {M : Type -> Type}
        {smT : SHeapSpecM MT} {cmM : CHeapSpecM M}
        {RM : forall {AT A} (R : Rel AT A), Rel (MT AT) (M A)}
        {rm : RHeapSpecM (@RM)}.

      #[export] Instance rexec_instruction (i : AST) {w} :
        Related (RVal ty_xlenbits -> RM (RVal ty_xlenbits))
          (cexec_instruction i) w (sexec_instruction (w := w) i).
      Proof.
        unfold cexec_instruction, sexec_instruction. solve_related.
      Qed.

      #[export] Instance rexec_block_addr (b : list AST) {w} :
        Related (RVal ty_xlenbits -> RVal ty_xlenbits -> RM (RVal ty_xlenbits))
            (cexec_block_addr b) w
            (sexec_block_addr b (w := w)).
      Proof.
        revert w; induction b; intros w; cbn [cexec_block_addr sexec_block_addr]; solve_related.
      Qed.

      #[export] Instance rexec_triple_addr {Σ : LCtx}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AST)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) {w} :
        Related (RM RUnit)
            (cexec_triple_addr req b ens) w
            (sexec_triple_addr req b ens w).
      Proof.
        unfold cexec_triple_addr, sexec_triple_addr. solve_related.
      Qed.

      End Generic.

      Lemma rblock_verification_condition {Σ : LCtx}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AST)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) {w} :
        ⊢ RSat LogicalSoundness.RProp (w := w)
            (cblock_verification_condition req b ens)
            (sblock_verification_condition req b ens w).
      Proof.
        unfold cblock_verification_condition, sblock_verification_condition. solve_related.
      Qed.

    End Relational.

    Section Soundness.

      Import iris.base_logic.lib.iprop iris.proofmode.proofmode.
      Import RiscvPmpProgramLogic.
      Import RiscvPmpProgramLogic.ProgLog.
      Import RiscvPmpShallowSoundness.
      Import CHeapSpec.

      Context {Σ} {GS : sailGS Σ}.

      Fixpoint ptsto_instrs (a : Val ty_word) (instrs : list AST) : iProp Σ :=
        match instrs with
        | cons inst insts => (interp_ptsto_instr a inst ∗ ptsto_instrs (bv.add a bv_instrsize) insts)%I
        | nil => True%I
        end.
      (* Arguments ptsto_instrs {Σ H} a%_Z_scope instrs%_list_scope : simpl never. *)

      Definition semTripleOneInstrStep (PRE : iProp Σ) (instr : AST) (POST : Val ty_word -> iProp Σ) (a : Val ty_word) : iProp Σ :=
        semTriple [env] (PRE ∗ (∃ v, lptsreg nextpc v) ∗ lptsreg pc a ∗ interp_ptsto_instr a instr)
          (FunDef RiscvPmpProgram.loop_body)
          (fun ret _ => (∃ an, lptsreg nextpc an ∗ lptsreg pc an ∗ POST an) ∗ interp_ptsto_instr a instr)%I.

      Definition semTripleBlock (PRE : Val ty_word -> iProp Σ) (instrs : list AST) (POST : Val ty_word -> Val ty_word -> iProp Σ) : iProp Σ :=
        (∀ a,
           (PRE a ∗ pc ↦ᵣ a ∗ (∃ v, nextpc ↦ᵣ v) ∗ ptsto_instrs a instrs) -∗
           (∀ an, pc ↦ᵣ an ∗ (∃ v, nextpc ↦ᵣ v) ∗ ptsto_instrs a instrs ∗ POST a an -∗ WP_loop) -∗
           WP_loop)%I.
      #[global] Arguments semTripleBlock PRE%_I instrs POST%_I.

      Lemma sound_stm_aux {τ} {PRE} {s : Stm [ctx] τ} {POST} :
        ⦃ PRE ⦄ s; [env] ⦃ POST ⦄ → ⊢ semTriple [env] PRE s POST.
      Proof.
        iIntros (Htrip) "PRE".
        iApply sound_stm; eauto using foreignSemBlockVerif, lemSemBlockVerif.
        iApply contractsSound.
      Qed.

      Lemma sound_exec_instruction {instr} a Φ (h : SCHeap) :
        cexec_instruction (M := CHeapSpec) instr a Φ h ->
        ⊢ semTripleOneInstrStep (interpret_scheap h) instr
            (fun an => ∃ h' : SCHeap, interpret_scheap h' ∧ ⌜Φ an h'⌝) a.
      Proof.
        cbv [cexec_instruction exec_instruction_prologue CHeapSpecM.produce
             CStoreT.evalStoreT CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic CHeapSpec.angelic
             CHeapSpec.assert_formula CHeapSpec.produce_chunk CHeapSpec.lift_purespec
             CPureSpec.produce_chunk CPureSpec.pure CPureSpec.demonic CPureSpec.angelic
             CPureSpec.assert_formula CPureSpec.assert_pathcondition].
        cbn - [CHeapSpecM.consume].
        iIntros (Hverif) "(Hheap & [%npc Hnpc] & Hpc & Hinstrs)".
        specialize (Hverif npc). apply sound_cexec in Hverif.
        iApply (semWP_mono with "[-]").
        iApply (sound_stm foreignSemBlockVerif lemSemBlockVerif Hverif with "[] [$]").
        iApply contractsSound.
        iIntros ([v|m] _); last done; iIntros "(%h1 & Hh1 & %Htrip)". clear Hverif.
        cbn - [CHeapSpecM.consume] in Htrip. destruct Htrip as [an Htrip].
        iPoseProof (consume_sound _ _ Htrip with "Hh1")
          as "[(Hpc & $ & Han) (%h2 & Hh2 & %HΦ)]".
        iExists an. cbn. by iFrame.
      Qed.

      Lemma sound_exec_block_addr {instrs ainstr apc} Φ (h : SCHeap) :
        cexec_block_addr (M := CHeapSpec) instrs ainstr apc Φ h ->
        interpret_scheap h ∗ lptsreg pc apc ∗ (∃ v, lptsreg nextpc v) ∗ ptsto_instrs ainstr instrs ⊢
        (∀ an, lptsreg pc an ∗ (∃ v, lptsreg nextpc v) ∗ ptsto_instrs ainstr instrs ∗
               (∃ h', interpret_scheap h' ∧ ⌜Φ an h'⌝) -∗ WP_loop) -∗ WP_loop.
      Proof.
        revert ainstr apc Φ h.
        induction instrs as [|instr instrs]; cbn [cexec_block_addr]; intros ainstr apc Φ h;
          cbv [CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic CHeapSpec.angelic
             CHeapSpec.assert_formula CHeapSpec.produce_chunk CHeapSpec.lift_purespec
             CPureSpec.produce_chunk CPureSpec.pure CPureSpec.demonic CPureSpec.angelic
             CPureSpec.assert_formula CPureSpec.assert_pathcondition].
        - intros HΦ. iIntros "(Hpre & Hpc & Hnpc & _) Hk".
          iApply "Hk"; iFrame; auto.
        - intros [-> Hverif%sound_exec_instruction].
          unfold semTripleOneInstrStep, semTriple in Hverif.
          iIntros "(Hh & Hpc & Hnpc & Hinstr & Hinstrs) Hk".
          iApply semWP_fun_loop. iSplit; last done. iIntros (Γon δon).
          iApply semWP_seq.
          iApply semWP_call_inline.
          iApply (semWP_mono with "[-Hinstrs Hk] [Hinstrs Hk]").
          iApply Hverif. iFrame. clear Hverif.
          cbn.
          iIntros ([v|m] _); last (iIntros "_"; now rewrite semWP_fail);
            iIntros "([%an (Hnpc & Hpc & Hk2)] & Hinstr)".
          iDestruct "Hk2" as "(%h' & Hh' & %Hexec)".
          specialize (IHinstrs _ _ _ _ Hexec). clear Hexec.
          iApply (semWP_call_inline loop).
          iApply (IHinstrs with "[$Hh' $Hpc Hnpc $Hinstrs]").
          { now iExists an. }
          iIntros (an2) "(Hpc & Hnpc & Hinstrs & HPOST)".
          iApply ("Hk" with "[$]").
      Qed.

      Lemma sound_cexec_triple_addr {Γ : LCtx} {pre post instrs} {ι : Valuation Γ} :
        cexec_triple_addr (M := CHeapSpec) pre instrs post (fun _ _ => True) []%list ->
        ⊢ semTripleBlock (λ a : Val ty_word, asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a])) instrs
            (λ a na : Val ty_word, asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        cbv [cexec_triple_addr].
        cbn [CHeapSpecM.bind CHeapSpecM.demonic CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec CPureSpec.demonic].
        cbv [CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec CPureSpec.demonic].
        iIntros (Htrip a) "(Hpre & Hpc & Hnpc & Hinstrs) Hk".
        rewrite CHeapSpec.wp_demonic_ctx in Htrip.
        specialize (Htrip ι a). apply produce_sound in Htrip.
        iPoseProof (Htrip with "[$] Hpre") as "(%h2 & [Hh2 %Hexec])". clear Htrip.
        apply sound_exec_block_addr in Hexec.
        iApply (Hexec with "[$]"). clear Hexec.
        iIntros (an2) "(Hpc & Hnpc & Hinstrs & (%h3 & [Hh3 %Hconsume]))".
        apply consume_sound in Hconsume.
        iPoseProof (Hconsume with "Hh3") as "[HPOST Hheap]".
        iApply ("Hk" with "[$]").
      Qed.

      Lemma sound_cblock_verification_condition {Γ pre post instrs} :
        cblock_verification_condition pre instrs post ->
        forall ι : Valuation Γ,
        ⊢ semTripleBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
            instrs
            (fun a na => asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        intros Hverif ι.
        now apply sound_cexec_triple_addr.
      Qed.

      Lemma sound_sblock_verification_condition {Γ pre post instrs} :
        safeE (postprocess2 (sblock_verification_condition pre instrs post wnil)) ->
        forall ι : Valuation Γ,
        ⊢ semTripleBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
            instrs
            (fun a na => asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        intros Hverif ι.
        apply sound_cexec_triple_addr.
        apply (safeE_safe nenv.nil), postprocess2_sound in Hverif.
        apply LogicalSoundness.psafe_safe in Hverif; [|done].
        revert Hverif.
        apply (rexec_triple_addr (RM := @RHeapSpec)).
        - easy.
        - easy.
        - easy.
        - constructor.
      Qed.

    End Soundness.

  End BlockVerificationDerived.

  Section AnnotatedBlockVerification.

    Section Debug.

      Import option.notations.

      Record DebugBlockver (Σ : LCtx) : Type :=
        MkDebugBlockver
          { debug_blockver_pathcondition          : PathCondition Σ;
            debug_blockver_heap                   : SHeap Σ;
          }.
      Record EDebugBlockver : Type :=
        MkEDebugBlockver
          { edebug_blockver_pathcondition          : list EFormula;
            edebug_blockver_heap                   : list EChunk;
          }.
      #[export] Instance EraseDebugBlockver : Erase DebugBlockver EDebugBlockver :=
        fun _ '(MkDebugBlockver pcv h) => MkEDebugBlockver (erase pcv) (erase h).
      #[export] Instance SubstDebugBlockver : Subst DebugBlockver :=
        fun Σ0 d Σ1 ζ01 =>
          match d with
          | MkDebugBlockver pc1 h => MkDebugBlockver (subst pc1 ζ01) (subst h ζ01)
          end.
      #[export] Instance SubstSUDebugBlockver `{SubstUniv Sb} : SubstSU Sb DebugBlockver :=
        fun Σ0 Σ1 d ζ01 =>
          match d with
          | MkDebugBlockver pc1 h => MkDebugBlockver (substSU pc1 ζ01) (substSU h ζ01)
          end.

      #[export] Instance SubstLawsDebugBlockver : SubstLaws DebugBlockver.
      Proof.
        constructor.
        - intros ? []; cbn; now rewrite ?subst_sub_id.
        - intros ? ? ? ? ? []; cbn; now rewrite ?subst_sub_comp.
      Qed.

      #[export] Instance SubstSULawsDebugBlockver `{SubstUnivLaws Sb} :
        SubstSULaws Sb DebugBlockver.
      Proof.
        intros ? ? ? ? ? [pc h]; cbn; f_equal; now apply substSU_trans.
      Qed.

      #[export] Instance OccursCheckDebugBlockver : OccursCheck DebugBlockver :=
        fun Σ x xIn d =>
          match d with
          | MkDebugBlockver pc1 h =>
              pc' <- occurs_check xIn pc1 ;;
              h'  <- occurs_check xIn h ;;
              Some (MkDebugBlockver pc' h')
          end.

      (* #[export] Instance GenOccursCheckDebugBlockver : GenOccursCheck DebugBlockver := *)
      (*   fun Σ d => *)
      (*     match d with *)
      (*     | MkDebugBlockver pc1 h => *)
      (*         liftBinOp (fun _ pc' h' => MkDebugBlockver pc' h') (gen_occurs_check pc1) (gen_occurs_check h) *)
      (*     end. *)

    End Debug.

    Import RiscvPmpBlockVerifSpec.

    Section Symbolic.

      Import ModalNotations.
      Import SHeapSpecM.
      Import SHeapSpecM.notations.

      Section Generic.

      Context {M : TYPE -> TYPE} {sm : SHeapSpecM M}.

      Fixpoint sexec_annotated_block_addr (b : list AnnotInstr) :
        ⊢ STerm ty_xlenbits -> STerm ty_xlenbits -> M (STerm ty_xlenbits) :=
        fun w0 ainstr apc =>
          match b with
          | nil       => pure apc
          | cons instr b' =>
              match instr with
              | AnnotAST i =>
                  ⟨ θ1 ⟩ _    <- assert_formula
                                   (fun _ => amsg.empty)
                                   (formula_relop bop.eq ainstr apc) ;;
                  ⟨ θ2 ⟩ apc' <- sexec_instruction i (persist__term apc θ1) ;;
                  sexec_annotated_block_addr b'
                    (term_binop bop.bvadd
                       (persist__term ainstr (θ1 ∘ θ2))
                       (term_val ty_word bv_instrsize))
                    apc'
              | AnnotDebugBreak =>
                  debug
                    (fun (h0 : SHeap w0) =>
                       amsg.mk
                         {| debug_blockver_pathcondition := wco w0;
                            debug_blockver_heap := h0
                         |})
                    (pure apc)
              | AnnotLemmaInvocation l es =>
                  let args := seval_exps [env] es in
                  ⟨ θ1 ⟩ _ <- call_lemma (lemma_environment l) args ;;
                  sexec_annotated_block_addr b'
                    (persist__term ainstr θ1)
                    (persist__term apc θ1)
              end
          end.

      Definition sexec_annotated_block_triple_addr {Σ : LCtx}
        (req : Assertion (Σ ▻ ("a"::ty_xlenbits))) (b : list AnnotInstr)
        (ens : Assertion (Σ ▻ ("a"::ty_xlenbits) ▻ ("an"::ty_xlenbits))) :
        ⊢ M Unit :=
        fun _ =>
          ⟨ θ1 ⟩ lenv1 <- demonic_ctx id Σ ;;
          ⟨ θ2 ⟩ a2 <- demonic (Some "a") _ ;;
          let lenv2 := nenv.snoc (persist (A := Sub Σ) lenv1 θ2) _ a2 in
          ⟨ θ3 ⟩ _ <- produce req lenv2 ;;
          let a3 := persist__term a2 θ3 in
          ⟨ θ4 ⟩ na <- sexec_annotated_block_addr b a3 a3 ;;
          let lenv4 := persist lenv2 (θ3 ∘ θ4) in
          consume ens lenv4.["an"∷ty_xlenbits ↦ na].

      End Generic.

      (* This is a VC for triples, for doubles we probably need to talk
       about the continuation of a block. *)
      Definition sannotated_block_verification_condition {Σ : LCtx}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AnnotInstr)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : ⊢ 𝕊 :=
        (* SHeapSpec does not perform a leakcheck. We could include one here. *)
        fun w => SHeapSpec.run (sexec_annotated_block_triple_addr (M := SHeapSpec) req b ens w).

    End Symbolic.

    Section Shallow.

      Import CHeapSpecM CHeapSpecM.notations.

      Section Generic.

      Context {M : Type -> Type} {cm : CHeapSpecM M}.

      Fixpoint cexec_annotated_block_addr (b : list AnnotInstr) :
        Val ty_xlenbits -> Val ty_xlenbits -> M (Val ty_xlenbits) :=
        fun ainstr apc =>
          match b with
          | nil       => pure apc
          | cons instr b' =>
              match instr with
              | AnnotAST i =>
                  _ <- assert_formula (ainstr = apc) ;;
                  apc' <- cexec_instruction i apc ;;
                  cexec_annotated_block_addr b' (bv.add ainstr bv_instrsize) apc'
              | AnnotDebugBreak => debug (pure apc)
              | AnnotLemmaInvocation l es =>
                  let args := evals es [env] in
                  _ <- call_lemma (lemma_environment l) args ;;
                  cexec_annotated_block_addr b' ainstr apc
              end
          end.

      Definition cexec_annotated_block_triple_addr {Σ}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AnnotInstr)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) :
        M unit :=
        lenv <- demonic_ctx Σ ;;
        a  <- demonic _ ;;
        _  <- produce req lenv.["a"∷ty_xlenbits ↦ a]  ;;
        na <- cexec_annotated_block_addr b a a ;;
        consume ens lenv.["a"∷ty_xlenbits ↦ a].["an"∷ty_xlenbits ↦ na].

      Context {RM : forall {A}, relation A -> relation (M A)} {mm : MHeapSpecM M (@RM)}.

      #[export] Instance mon_cexec_annotated_block_addr {instrs ainstr apc} :
        Proper (RM eq) (cexec_annotated_block_addr instrs ainstr apc).
      Proof.
        revert ainstr apc.
        induction instrs; cbn [cexec_annotated_block_addr]; try solve_monotonic.
        destruct a; solve_monotonic.
      Qed.

      End Generic.

      Definition cannotated_block_verification_condition {Σ : LCtx}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AnnotInstr)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) : Prop :=
        (* SHeapSpec does not perform a leakcheck. We could include one here. *)
        CHeapSpec.run (cexec_annotated_block_triple_addr (M := CHeapSpec) req b ens).

    End Shallow.

    Section Relational.

      Import RiscvPmpSymbolicSoundness.

      Import RiscvPmpShallowSoundness.
      Import StoreT.
      Import logicalrelation logicalrelation.notations.
      Import proofmode.
      Import iris.proofmode.proofmode.
      Import (hints) HeapSpec.

      Section Generic.

      Context {MT : TYPE -> TYPE} {M : Type -> Type}
        {smT : SHeapSpecM MT} {cmM : CHeapSpecM M}
        {RM : forall {AT A} (R : Rel AT A), Rel (MT AT) (M A)}
        {rm : RHeapSpecM (@RM)}.

      #[export] Instance rexec_annotated_block_addr (b : list AnnotInstr) {w} :
        Related (RVal ty_xlenbits -> RVal ty_xlenbits -> RM (RVal ty_xlenbits))
            (cexec_annotated_block_addr b) w
            (sexec_annotated_block_addr b (w := w)).
      Proof.
        revert w; induction b as [|instr b]; intros w;
        cbn [cexec_annotated_block_addr sexec_annotated_block_addr]; solve_related.
      Qed.

      #[export] Instance rexec_annotated_block_triple_addr {Σ}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AnnotInstr)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) {w} :
        Related (RM RUnit)
            (cexec_annotated_block_triple_addr req b ens) w
            (sexec_annotated_block_triple_addr req b ens w).
      Proof.
        unfold cexec_annotated_block_triple_addr, sexec_annotated_block_triple_addr. solve_related.
      Qed.

      End Generic.

      Lemma rannotated_block_verification_condition {Σ}
        (req : Assertion (Σ ▻ "a"∷ty_xlenbits)) (b : list AnnotInstr)
        (ens : Assertion (Σ ▻ "a"∷ty_xlenbits ▻ "an"∷ty_xlenbits)) {w} :
        ⊢ ℛ⟦LogicalSoundness.RProp⟧
            (cannotated_block_verification_condition req b ens)
            (sannotated_block_verification_condition req b ens w).
      Proof.
        unfold cannotated_block_verification_condition, sannotated_block_verification_condition.
        solve_related.
      Qed.

    End Relational.

    Section Soundness.

      Import iris.base_logic.lib.iprop iris.proofmode.proofmode.
      Import RiscvPmpProgramLogic.
      Import RiscvPmpProgramLogic.ProgLog.
      Import RiscvPmpShallowSoundness.
      Import CHeapSpec.

      Context {Σ} {GS : sailGS Σ} {rG : trivGS Σ}.

      Lemma sound_exec_annotated_block_addr {instrs ainstr apc} (h : SCHeap) (POST : Val ty_xlenbits -> iProp Σ) :
        LemmaSem ->
        cexec_annotated_block_addr (M := CHeapSpec) instrs ainstr apc (fun res h' => interpret_scheap h' ⊢ POST res) h ->
        ⊢ ((interpret_scheap h ∗ lptsreg pc apc ∗ (∃ v, lptsreg nextpc v) ∗ ptsto_instrs ainstr (omap extract_AST instrs)) -∗
           (∀ an, lptsreg pc an ∗ (∃ v, lptsreg nextpc v) ∗ ptsto_instrs ainstr (omap extract_AST instrs) ∗ POST an -∗ WP_loop) -∗
           WP_loop)%I.
      Proof.
        intros lemSem.
        revert ainstr apc h POST.
        induction instrs as [|instr instrs]; cbn; intros ainstr apc h POST.
        - iIntros (->) "(Hpre & Hpc & Hnpc & _) Hk".
          iApply "Hk"; iFrame.
        - cbv [CHeapSpecM.bind CHeapSpecM.pure CHeapSpecM.demonic CHeapSpecM.angelic
             CHeapSpecM.assert_formula CHeapSpecM.produce_chunk CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.pure CHeapSpec.demonic CHeapSpec.angelic
             CHeapSpec.assert_formula CHeapSpec.produce_chunk CHeapSpec.lift_purespec
             CPureSpec.produce_chunk CPureSpec.pure CPureSpec.demonic CPureSpec.angelic
             CPureSpec.assert_formula CPureSpec.assert_pathcondition].
          destruct instr as [instr| |Δ lem es].
          + intros [-> Hverif]. cbn [extract_AST ptsto_instrs].
            iIntros "(Hh & Hpc & Hnpc & Hinstr & Hinstrs) Hk".
            iApply semWP_fun_loop. iSplit; last done. iIntros (Γon δon).
            iApply semWP_seq.
            iApply semWP_call_inline.
            iApply (semWP_mono with "[-Hinstrs Hk]").
            { iApply (sound_exec_instruction Hverif). iFrame. }
            clear Hverif.
            iIntros ([v|m] _); last (iIntros "_"; now rewrite semWP_fail);
              iIntros "([%an (Hnpc & Hpc & (%h2 & Hh2 & %Hverif))] & Hinstr)".
            iApply (semWP_call_inline loop).
            specialize (IHinstrs _ _ _ _ Hverif).
            iApply (IHinstrs with "[$Hh2 $Hpc Hnpc $Hinstrs]").
            by iExists _.
            iIntros (an2) "(Hpc & Hnpc & Hinstrs & HPOST)".
            iApply ("Hk" with "[$]").
          + iIntros (->) "(Hh & Hpc & Hnpc & Hinstrs) Hk".
            now iApply ("Hk" with "[$Hpc $Hnpc $Hinstrs Hh]").
          + iIntros (Hlemcall) "(Hh & Hpc & Hnpc & Hinstrs) Hk".
            pose proof (Hlem := lemSem _ lem). cbn in Hlem.
            apply call_lemma_sound in Hlemcall. destruct Hlemcall. cbn in *.
            iPoseProof (H with "Hh") as "(%ι & %Heq & Hreq & Hk2)". clear H.
            iPoseProof (Hlem with "Hreq") as "Hens".
            iPoseProof ("Hk2" with "Hens") as "(%h' & Hh' & %Hk2)".
            apply IHinstrs in Hk2.
            iApply (Hk2 with "[$Hh' $Hpc $Hnpc $Hinstrs] Hk").
      Qed.

      Definition semTripleAnnotatedBlock (PRE : Val ty_word -> iProp Σ)
        (instrs : list AnnotInstr) (POST : Val ty_word -> Val ty_word -> iProp Σ) : iProp Σ :=
        (∀ a,
           (PRE a ∗ pc ↦ᵣ a ∗ (∃ v, nextpc ↦ᵣ v) ∗ ptsto_instrs a (omap extract_AST instrs)) -∗
           (∀ an, pc ↦ᵣ an ∗ (∃ v, nextpc ↦ᵣ v) ∗ ptsto_instrs a (omap extract_AST instrs) ∗ POST a an -∗ WP_loop) -∗
           WP_loop)%I.
      Global Arguments semTripleAnnotatedBlock PRE%_I instrs POST%_I.

      Lemma sound_cexec_annotated_block_triple_addr {Γ pre post instrs} :
        LemmaSem ->
        (cexec_annotated_block_triple_addr (M := CHeapSpec) (Σ := Γ) pre instrs post (λ _ _ , True) []%list) ->
        forall ι : Valuation Γ,
        ⊢ semTripleAnnotatedBlock (λ a : Val ty_word, asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a])) instrs
            (λ a na : Val ty_word, asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        intros lemSem Hexec ι.
        iIntros (a) "(Hpre & Hpc & Hnpc & Hinstrs) Hk".
        hnf in Hexec.
        cbn [CHeapSpecM.bind CHeapSpecM.demonic CHeapSpec.cheapspecm_cheapspec
             CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec
             CPureSpec.demonic] in Hexec.
        cbv [CHeapSpec.bind CHeapSpec.demonic CHeapSpec.lift_purespec
             CPureSpec.demonic] in Hexec.
        rewrite CHeapSpec.wp_demonic_ctx in Hexec.
        specialize (Hexec ι a).
        iPoseProof (produce_sound _ _ Hexec with "[//] [$Hpre]") as "(%h2 & Hh2 & %Hexec')".
        clear Hexec.
        iApply (sound_exec_annotated_block_addr (apc := a) h2 with "[$Hh2 $Hpc $Hnpc $Hinstrs]"); auto.
        revert Hexec'.
        apply (mon_cexec_annotated_block_addr (RM := @MHeapSpec)).
        intros [? ?] ? <- h3 Hcons.
        iIntros "Hh3".
        now iPoseProof (consume_sound _ _ Hcons with "Hh3") as "[Hcons _]".
      Qed.

      Lemma sound_sannotated_block_verification_condition {Γ pre post instrs} :
        LemmaSem ->
        safeE (postprocess2 (sannotated_block_verification_condition (Σ := Γ)
                              pre instrs post wnil)) ->
        forall ι : Valuation Γ,
        ⊢ semTripleAnnotatedBlock (fun a => asn.interpret pre (ι.[("a"::ty_xlenbits) ↦ a]))
            instrs (fun a na => asn.interpret post (ι.[("a"::ty_xlenbits) ↦ a].[("an"::ty_xlenbits) ↦ na])).
      Proof.
        unfold sannotated_block_verification_condition, SHeapSpec.run.
        intros lemSem Hverif ι.
        apply sound_cexec_annotated_block_triple_addr; auto.
        apply (safeE_safe nenv.nil), postprocess2_sound in Hverif.
        apply LogicalSoundness.psafe_safe in Hverif; [|done].
        revert Hverif.
        apply (rexec_annotated_block_triple_addr (RM := @RHeapSpec)).
        - easy.
        - easy.
        - easy.
        - constructor.
      Qed.

    End Soundness.

  End AnnotatedBlockVerification.
End RiscvPmpBlockVerifPartialVerifier.
