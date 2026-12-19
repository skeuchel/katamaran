(******************************************************************************)
(* Copyright (c) 2019 Dominique Devriese, Georgy Lukyanov,                    *)
(*   Sander Huyghebaert, Steven Keuchel                                       *)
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
     Arith.PeanoNat
     Bool.Bool
     Classes.Morphisms
     Classes.Morphisms_Prop
     Classes.RelationClasses
     NArith.BinNat
     Program.Basics
     Relations.Relation_Definitions
     Strings.String
     Ring
     ZArith.BinInt.

From Equations Require Import
     Equations.
From Katamaran Require Import
     Environment
     Notations
     Prelude
     Bitvector
     Syntax.BinOps
     Syntax.Terms
     Syntax.TypeDecl
     Syntax.UnOps
     Syntax.Variables
     Tactics.

Import stdpp.base (Equiv, equiv).
Import stdpp.decidable (bool_decide, bool_decide_ext, bool_decide_and,
  bool_decide_true, bool_decide_false).
Import (notations) stdpp.base Prelude.
Import ctx.notations.
Import env.notations.

Local Set Implicit Arguments.

Module Type InstantiationOn
  (Import TY : Types)
  (Import TM : TermsOn TY).

  Local Abbreviation LCtx := (NCtx LVar Ty).
  Local Abbreviation Valuation Σ := (Env (fun xt : Binding LVar Ty => Val (type xt)) Σ).
  Local Abbreviation CStore := (@NamedEnv PVar Ty Val).

  (* This type class connects a symbolic representation of a type with its
     concrete / semi-concrete counterpart. The method 'inst' will instantiate
     all logic variables in a symbolic value to obtain the concrete value and
     'lift' injects the concrete type into the symbolic one. *)
  Class Inst (T : LCtx -> Type) (A : Type) : Type :=
    inst : forall {Σ}, T Σ -> Valuation Σ -> A.
  Class Lift (T : LCtx -> Type) (A : Type) : Type :=
    lift : forall {Σ}, A -> T Σ.
  #[global] Arguments inst {T A _ Σ} !_ ι.
  #[global] Arguments lift {T A _ Σ} !_.

  Lemma inst_eq_rect `{Inst AT A}
    {Σ Σ'} (t : AT Σ) (e : Σ = Σ') (ι : Valuation Σ'):
    inst (eq_rect Σ AT t Σ' e) ι =
    inst t (eq_rect Σ' (fun Σ => Valuation Σ) ι Σ (eq_sym e)).
  Proof. now subst. Qed.

  Lemma inst_eq_rect_indexed {I} {T : I -> LCtx -> Type} {A : I -> Type}
    {instTA : forall i, Inst (T i) (A i)} (i j : I) (e : j = i) :
    forall Σ (t : T j Σ) (ι : Valuation Σ),
    inst (eq_rect j (fun i => T i Σ) t i e) ι =
    eq_rect j A (inst t ι) i e.
  Proof. now destruct e. Qed.

  Lemma inst_eq_rect_indexed_r {I} {T : I -> LCtx -> Type} {A : I -> Type}
    {instTA : forall i, Inst (T i) (A i)} (i j : I) (e : i = j) :
    forall Σ (t : T j Σ) (ι : Valuation Σ),
    inst (eq_rect_r (fun i => T i Σ) t e) ι = eq_rect_r A (inst t ι) e.
  Proof. now destruct e. Qed.

  #[export] Instance inst_list {T : LCtx -> Type} {A : Type} `{Inst T A} :
    Inst (List T) (list A) := fun Σ xs ι => List.map (fun x => inst x ι) xs.
  #[export] Instance lift_list {T : LCtx -> Type} {A : Type} `{Lift T A} :
    Lift (List T) (list A) := fun Σ => List.map lift.

  #[export] Instance inst_const {A} : Inst (Const A) A | 10 := fun Σ x ι => x.
  #[export] Instance lift_const {A} : Lift (Const A) A | 10 := fun Σ x => x.

  #[export] Instance inst_env {T : Set} {S : LCtx -> T -> Set} {A : T -> Set}
    {InstSA : forall τ : T, Inst (fun Σ => S Σ τ) (A τ)} {Γ : Ctx T} :
    Inst (fun Σ => Env (S Σ) Γ) (Env A Γ) :=
    fun Σ xs ι => env.map (fun (b : T) (s : S Σ b) => inst s ι) xs.
  #[export] Instance lift_env {T : Set} {S : LCtx -> T -> Set} {A : T -> Set}
    {InstSA : forall τ : T, Lift (fun Σ => S Σ τ) (A τ)} {Γ : Ctx T} :
    Lift (fun Σ => Env (S Σ) Γ) (Env A Γ) :=
    fun Σ => env.map (fun (b : T) (a : A b) => lift a).

  Lemma inst_env_snoc {B : Set} {AT : LCtx -> B -> Set}
    {A : B -> Set} {_ : forall b : B, Inst (fun Σ => AT Σ b) (A b)}
    {Γ : Ctx B} {Σ} (ι : Valuation Σ) (E : Env (AT Σ) Γ) (b : B) (a : AT Σ b) :
    inst (env.snoc E b a) ι = env.snoc (inst E ι) b (inst a ι).
  Proof. reflexivity. Qed.

  #[export] Instance inst_term : forall {σ}, Inst (fun Σ => Term Σ σ) (Val σ) :=
    fix inst_term {σ : Ty} [Σ : LCtx] (t : Term Σ σ) (ι : Valuation Σ) {struct t} : Val σ :=
    match t in Term _ σ return Val σ with
    | term_var_in bIn            => env.lookup ι bIn
    | term_val _ v               => v
    | term_binop op t1 t2        => bop.eval op
                                      (inst (Inst := @inst_term _) t1 ι)
                                      (inst (Inst := @inst_term _) t2 ι)
    | term_unop op t             => uop.eval op
                                      (inst (Inst := @inst_term _) t ι)
    | term_tuple ts              =>
        envrec.of_env (inst (Inst := inst_env (InstSA := @inst_term)) ts ι)
    | @term_union _ U K t        => unionv_fold U (existT K (inst (Inst := inst_term) t ι))
    | @term_record _ R ts        =>
        let InstTerm xt := @inst_term (@type recordf Ty xt) in
        recordv_fold R (inst (Inst := inst_env (InstSA := InstTerm)) ts ι)
    end.
  #[export] Instance lift_term {σ} : Lift (fun Σ => Term Σ σ) (Val σ) :=
    fun Σ v => term_val σ v.

  #[export] Instance inst_sub {Σ} : Inst (Sub Σ) (Valuation Σ) :=
    inst_env.

  Class InstSubst (T : LCtx -> Type) (A : Type) `{Inst T A, Subst T} : Prop :=
    inst_subst : forall {Σ Σ'} (ζ : Sub Σ Σ') (ι : Valuation Σ') (t : T Σ),
        inst (subst t ζ) ι = inst t (inst ζ ι).
  Class InstLift (T : LCtx -> Type) (A : Type) `{Inst T A, Lift T A} : Prop :=
    inst_lift : forall {Σ} (ι : Valuation Σ) (a : A),
        inst (lift a) ι = a.

  Arguments InstSubst T A {_ _}.
  Arguments InstLift T A {_ _}.

  #[export] Instance inst_subst_list {T : LCtx -> Set} {A : Set} `{InstSubst T A} :
    InstSubst (List T) (list A).
  Proof.
    intros ? ? ζ ι xs.
    rewrite substlist_is_map_subst.
    unfold inst, inst_list at 1.
    rewrite List.map_map.
    apply List.map_ext, inst_subst.
  Qed.

  #[export] Instance inst_lift_list {T : LCtx -> Set} {A : Set} `{InstLift T A} :
    InstLift (List T) (list A).
  Proof.
    intros Σ ι a. unfold inst, inst_list, lift, lift_list.
    rewrite List.map_map, <- List.map_id.
    apply List.map_ext, inst_lift.
  Qed.

  #[export] Instance inst_subst_const {A} `{finite.Finite A} :
    InstSubst (Const A) A.
  Proof. intros ? ? ζ ι t. reflexivity. Qed.

  #[export] Instance inst_lift_const {A} `{finite.Finite A} :
    InstLift (Const A) A.
  Proof. intros ? ι a. reflexivity. Qed.

  #[export] Instance inst_subst_env {T : Set} {S : LCtx -> T -> Set} {A : T -> Set}
         {_ : forall τ : T, Inst (fun Σ => S Σ τ) (A τ)}
         {_ : forall τ : T, Subst (fun Σ => S Σ τ)}
         {_ : forall τ : T, InstSubst (fun Σ => S Σ τ) (A τ)}
         {Γ : Ctx T} :
    InstSubst (fun Σ => Env (S Σ) Γ) (Env A Γ).
  Proof.
    intros ? ? ζ ι E.
    unfold inst, inst_env, subst, SubstEnv at 1.
    rewrite env.map_map. apply env.map_ext.
    intros b s; apply inst_subst.
  Qed.

  #[export] Instance inst_lift_env {T : Set} {S : LCtx -> T -> Set} {A : T -> Set}
         {_ : forall τ : T, Inst (fun Σ => S Σ τ) (A τ)}
         {_ : forall τ : T, Lift (fun Σ => S Σ τ) (A τ)}
         {_ : forall τ : T, InstLift (fun Σ => S Σ τ) (A τ)}
         {Γ : Ctx T} :
    InstLift (fun Σ => Env (S Σ) Γ) (Env A Γ).
  Proof.
    intros ? ι E.
    unfold inst, inst_env, lift, lift_env.
    rewrite env.map_map. apply env.map_id_eq.
    intros; apply inst_lift.
  Qed.

  #[export] Instance inst_subst_term {σ} : InstSubst (fun Σ => Term Σ σ) (Val σ).
  Proof.
    unfold InstSubst.
    induction t; cbn; try (repeat f_equal; auto; fail).
    - unfold inst, inst_sub, inst_env.
      now rewrite env.lookup_map.
    - f_equal. induction IH; cbn; now f_equal.
    - f_equal. induction IH; cbn; now f_equal.
  Qed.

  #[export] Instance inst_lift_term {σ} : InstLift (fun Σ => Term Σ σ) (Val σ).
  Proof. red. reflexivity. Qed.

  Lemma inst_term_relop_neg [Σ σ] (op : RelOp σ) (t1 t2 : Term Σ σ) :
    forall (ι : Valuation Σ),
      inst (T := fun Σ => Term Σ ty.bool) (term_relop_neg op t1 t2) ι =
        negb (bop.eval_relop_val op (inst t1 ι) (inst t2 ι)).
  Proof.
    destruct op; cbn; intros; unfold bv.sltb, bv.sleb, bv.ultb, bv.uleb;
      rewrite ?negb_involutive, <- ?Z.leb_antisym, <- ?Z.ltb_antisym,
      <- ?N.leb_antisym, <- ?N.ltb_antisym; try easy; try now destruct eq_dec.
  Qed.

  #[export] Instance inst_subst_sub {Σ} : InstSubst (Sub Σ) (Valuation Σ).
  Proof. apply inst_subst_env. Qed.

  #[export] Instance inst_lift_sub {Σ} : InstLift (Sub Σ) (Valuation Σ).
  Proof. apply inst_lift_env. Qed.

  Lemma inst_sub_wk1 {Σ b v} (ι : Valuation Σ) :
    inst sub_wk1 (ι ► (b ↦ v)) = ι.
  Proof.
    apply env.lookup_extensional. intros [x σ] ?.
    unfold inst, inst_sub, inst_env, sub_wk1.
    now rewrite env.map_tabulate, env.lookup_tabulate.
  Qed.

  Lemma inst_sub_id {Σ} (ι : Valuation Σ) :
    inst (sub_id Σ) ι = ι.
  Proof.
    apply env.lookup_extensional. intros [x τ] ?.
    unfold inst, inst_sub, inst_env, sub_id.
    now rewrite env.map_tabulate, env.lookup_tabulate.
  Qed.

  Lemma inst_sub_snoc {Σ0 Σ1} (ι : Valuation Σ1) (ζ : Sub Σ0 Σ1) b (t : Term Σ1 (type b)) :
    inst (sub_snoc ζ b t) ι = env.snoc (inst ζ ι) b (inst t ι).
  Proof. reflexivity. Qed.

  Lemma inst_env_cat {T : Set} {AT : LCtx -> T -> Set} {A : T -> Set}
     {instAT : forall τ : T, Inst (fun Σ : LCtx => AT Σ τ) (A τ)}
     {Σ : LCtx} {Γ Δ : Ctx T} (EΓ : Env (fun τ => AT Σ τ) Γ) (EΔ : Env (fun τ => AT Σ τ) Δ)
     (ι : Valuation Σ) :
    inst (EΓ ►► EΔ) ι = inst EΓ ι ►► inst EΔ ι.
  Proof.
    unfold inst, inst_env; cbn.
    now rewrite env.map_cat.
  Qed.

  Lemma inst_sub_cat {Σ Γ Δ : LCtx} (ζΓ : Sub Γ Σ) (ζΔ : Sub Δ Σ) (ι : Valuation Σ) :
    inst (A := Valuation _) (ζΓ ►► ζΔ) ι = inst ζΓ ι ►► inst ζΔ ι.
  Proof.
    apply (@inst_env_cat (LVar ∷ Ty) (fun Σ b => Term Σ (type b))).
  Qed.

  Lemma inst_sub_cat_left {Σ Δ : LCtx} (ι : Valuation Δ) (ιΔ : Valuation Σ) :
    inst (sub_cat_left Δ) (ιΔ ►► ι) = ιΔ.
  Proof.
    eapply env.lookup_extensional.
    intros b bInΔ.
    unfold inst, inst_sub, inst_env, sub_cat_left.
    rewrite ?env.lookup_map, env.lookup_tabulate. cbn.
    now rewrite env.lookup_cat_left.
  Qed.

  Lemma inst_sub_cat_left_drop {Σ Δ : LCtx} (ι : Valuation (Σ ▻▻ Δ)) :
    inst (sub_cat_left Δ) ι = env.drop Δ ι.
  Proof.
    eapply env.lookup_extensional.
    intros b bInΔ.
    unfold inst, inst_sub, inst_env, sub_cat_left.
    rewrite ?env.lookup_map, env.lookup_tabulate. cbn.
    now rewrite env.lookup_drop.
  Qed.

  Lemma inst_sub_cat_right {Σ Δ : LCtx} (ι : Valuation Δ) (ιΔ : Valuation Σ) :
    inst (sub_cat_right Δ) (ιΔ ►► ι) = ι.
  Proof.
    eapply env.lookup_extensional.
    intros b bInΔ.
    unfold inst, inst_sub, inst_env, sub_cat_right.
    rewrite ?env.lookup_map, env.lookup_tabulate. cbn.
    now rewrite env.lookup_cat_right.
  Qed.

  Lemma inst_sub_cat_right_take {Σ Δ : LCtx} (ι : Valuation (Σ ▻▻ Δ)) :
    inst (sub_cat_right Δ) ι = env.take Δ ι.
  Proof.
    eapply env.lookup_extensional.
    intros b bInΔ.
    unfold inst, inst_sub, inst_env, sub_cat_right.
    rewrite ?env.lookup_map, env.lookup_tabulate. cbn.
    now rewrite env.lookup_take_lt.
  Qed.

  Lemma inst_sub_up1 {Σ1 Σ2 b} (ζ12 : Sub Σ1 Σ2) (ι2 : Valuation Σ2) (v : Val (type b)) :
    inst (sub_up1 ζ12) (ι2 ► (b ↦ v)) = (inst ζ12 ι2) ► (b ↦ v).
  Proof.
    destruct b; unfold sub_up1.
    now rewrite inst_sub_snoc, inst_subst, inst_sub_wk1.
  Qed.

  Lemma inst_sub_up {Σ1 Σ2 Δ} (ζ12 : Sub Σ1 Σ2) (ι2 : Valuation Σ2) (ι : Valuation Δ) :
    inst (sub_up ζ12 Δ) (ι2 ►► ι) = inst ζ12 ι2 ►► ι.
  Proof.
    unfold sub_up.
    now rewrite inst_sub_cat, inst_subst, inst_sub_cat_left, inst_sub_cat_right.
  Qed.

  Lemma inst_sub_shift {Σ} (ι : Valuation Σ) {b} (bIn : b ∈ Σ) :
    inst (sub_shift bIn) ι = env.remove b ι bIn.
  Proof.
    rewrite env.remove_remove'.
    apply env.lookup_extensional. intros [y τ] yIn.
    unfold env.remove', sub_shift, inst, inst_sub, inst_env.
    now rewrite env.lookup_map, ?env.lookup_tabulate.
  Qed.

  Lemma inst_sub_single_shift {Σ} (ι : Valuation Σ) {x σ} (xIn : x∷σ ∈ Σ) (t : Term (Σ - x∷σ) σ) :
    inst t (inst (sub_shift xIn) ι) = env.lookup ι xIn ->
    inst (sub_single xIn t) (inst (sub_shift xIn) ι) = ι.
  Proof.
    rewrite inst_sub_shift, env.remove_remove'. intros HYP.
    apply env.lookup_extensional. intros y yIn.
    unfold inst, inst_sub, inst_env, sub_single; cbn.
    rewrite env.lookup_map, env.lookup_tabulate.
    destruct (ctx.occurs_check_view); [easy|cbn].
    unfold env.remove'. now rewrite env.lookup_tabulate.
  Qed.

  Lemma inst_remove {Σ1 Σ2 : LCtx} (ι : Valuation Σ2) (E : Sub Σ1 Σ2) {b} (bIn : b ∈ Σ1) :
    inst (env.remove b E bIn) ι = env.remove b (inst E ι) bIn.
  Proof.
    unfold inst, inst_sub, inst_env, Sub in *.
    now apply env.remove_map.
  Qed.

  Lemma sub_single_zero {Σ : LCtx} {x : LVar∷Ty} (t : Term Σ (type x)) :
    (sub_single ctx.in_zero t) = env.snoc (sub_id Σ) x t.
  Proof.
    eapply env.lookup_extensional.
    intros [x' σ'] ([|n] & eq); cbn in *.
    - now subst.
    - rewrite env.lookup_tabulate; cbn.
      now rewrite lookup_sub_id.
  Qed.

  Lemma inst_sub_single2 {Σ : LCtx} {x σ} (xIn : x∷σ ∈ Σ)
        (t : Term (Σ - x∷σ) σ) (ι : Valuation (Σ - x∷σ)) :
    inst (sub_single xIn t) ι = env.insert xIn ι (inst t ι).
  Proof.
    rewrite env.insert_insert_eq'.
    apply env.lookup_extensional. intros y yIn.
    unfold env.insert', sub_single; cbn.
    unfold inst at 1, inst_sub, inst_env.
    rewrite env.lookup_map, ?env.lookup_tabulate.
    now destruct (ctx.occurs_check_view xIn yIn).
  Qed.

  Lemma inst_lookup {Σ0 Σ1} (ι : Valuation Σ1) (ζ : Sub Σ0 Σ1) x τ (xIn : x∷τ ∈ Σ0) :
    inst (env.lookup ζ xIn) ι = env.lookup (inst (A := Valuation Σ0) ζ ι) xIn.
  Proof. unfold inst, inst_sub, inst_env. now rewrite env.lookup_map. Qed.

  Lemma inst_sub_single_shift_2 {Σ} (ι : Valuation Σ) {x σ} (xIn : x∷σ ∈ Σ) (t : Term (Σ - x∷σ) σ) :
    inst (sub_single xIn t) (inst (sub_shift xIn) ι) = ι ->
    inst t (inst (sub_shift xIn) ι) = env.lookup ι xIn.
  Proof.
    intros <-.
    rewrite <-inst_lookup.
    rewrite lookup_sub_single_eq.
    rewrite <-!inst_subst.
    now rewrite subst_shift_single.
  Qed.

  #[export] Instance inst_unit : Inst Unit unit :=
    fun _ x ι => x.
  #[export] Instance lift_unit : Lift Unit unit :=
    fun _ x => x.

  #[export] Instance inst_subst_unit : InstSubst Unit unit.
  Proof. red. reflexivity. Qed.
  #[export] Instance inst_lift_unit : InstLift Unit unit.
  Proof. red. reflexivity. Qed.

  #[export] Instance inst_pair {AT BT A B} `{Inst AT A, Inst BT B} :
    Inst (Pair AT BT) (A * B) :=
    fun Σ '(a , b) ι => (inst a ι, inst b ι).
  #[export] Instance lift_pair {AT BT A B} `{Lift AT A, Lift BT B} :
    Lift (Pair AT BT) (A * B) :=
    fun Σ '(a, b) => (lift a , lift b).

  #[export] Instance inst_subst_pair {AT BT A B} `{InstSubst AT A, InstSubst BT B} :
    InstSubst (Pair AT BT) (A * B).
  Proof. intros ? ? ? ? []; cbn; f_equal; apply inst_subst. Qed.

  #[export] Instance inst_lift_pair {AT BT A B} `{InstLift AT A, InstLift BT B} :
    InstLift (Pair AT BT) (A * B).
  Proof. intros ? ? []; cbn; f_equal; apply inst_lift. Qed.

  #[export] Instance inst_option {AT A} `{Inst AT A} : Inst (Option AT) (option A) :=
    fun Σ ma ι => option_map (fun a => inst a ι) ma.
  #[export] Instance lift_option {AT A} `{Lift AT A} : Lift (Option AT) (option A) :=
    fun Σ ma => option_map lift ma.

  #[export] Instance inst_subst_option {AT A} `{InstSubst AT A} :
    InstSubst (Option AT) (option A).
  Proof. intros ? ? ? ? []; cbn; f_equal; apply inst_subst. Qed.
  #[export] Instance inst_lift_option {AT A} `{InstLift AT A} :
    InstLift (Option AT) (option A).
  Proof. intros ? ? []; cbn; f_equal; apply inst_lift. Qed.

  #[export] Instance inst_store {Γ} : Inst (SStore Γ) (CStore Γ) :=
    inst_env.
  #[export] Instance inst_subst_store {Γ} : InstSubst (SStore Γ) (CStore Γ).
  Proof. apply inst_subst_env. Qed.
  #[export] Instance inst_lift_store {Γ} : InstLift (SStore Γ) (CStore Γ).
  Proof. apply inst_lift_env. Qed.

  Section SemanticEquivalence.

    Definition SEquiv T V {instTV : Inst T V} (Σ : LCtx) : relation (T Σ) :=
      fun s t => forall (ι : Valuation Σ), inst s ι = inst t ι.
    #[global] Typeclasses Opaque SEquiv.
    #[global] Arguments SEquiv T V {_} Σ.

    Definition seequiv_equivalence {T V} {instTV : Inst T V} {Σ} :
      Equivalence (SEquiv T V Σ).
    Proof.
      constructor. easy. easy. intros x y z ? ? ι.
      now transitivity (inst y ι).
    Qed.

    #[export] Instance term_equiv {Σ σ} : base.Equiv (Term Σ σ) :=
      SEquiv (fun Σ => Term Σ σ) (Val σ) Σ.
    #[export] Instance term_equivalence {Σ σ} : Equivalence (≡@{Term Σ σ}) :=
      seequiv_equivalence.
    #[export] Typeclasses Opaque term_equiv.

    #[export] Instance env_equiv {Σ σs} : base.Equiv (Env (Term Σ) σs) :=
      SEquiv (fun Σ => Env (Term Σ) σs) (Env Val σs) Σ.
    #[export] Instance seenv_equivalence {Σ σs} : Equivalence (≡@{Env (Term Σ) σs}) :=
      seequiv_equivalence.

    #[export] Instance nenv_equiv {N Σ} {Δ : NCtx N Ty} :
      base.Equiv (NamedEnv (Term Σ) Δ) :=
      SEquiv (fun Σ => NamedEnv (Term Σ) Δ) (NamedEnv Val Δ) Σ.
    #[export] Instance senamedenv_equivalence {N Σ} {Δ : NCtx N Ty} :
      Equivalence (≡@{NamedEnv (Term Σ) Δ}) :=
      seequiv_equivalence.

    #[local] Obligation Tactic :=
      repeat intro; cbn; f_equal; constructor_congruence; solve [ eauto ].

    #[export,program] Instance proper_term_binop {σ1 σ2 σ3} (op : BinOp σ1 σ2 σ3) [Σ] :
      Proper ((≡) ==> (≡) ==> (≡)) (term_binop (Σ:=Σ) op).
    #[export,program] Instance proper_term_unop {σ1 σ2} (op : UnOp σ1 σ2) [Σ] :
      Proper ((≡) ==> (≡)) (term_unop (Σ:=Σ) op).
    #[export,program] Instance proper_term_tuple {Σ σs} : Proper ((≡) ==> (≡)) (@term_tuple Σ σs).
    #[export,program] Instance proper_term_union {Σ U K} : Proper ((≡) ==> (≡)) (@term_union Σ U K).
    #[export,program] Instance proper_term_record {Σ R} : Proper ((≡) ==> (≡)) (@term_record Σ R).
    #[export,program] Instance proper_env_snoc {Σ σs} :
      Proper ((≡) ==> forall_relation (fun σ => (≡) ==> (≡)))
        (@env.snoc _ (Term Σ) σs).
    #[export,program] Instance proper_namedenv_snoc {N Σ} {Δ : NCtx N Ty} :
      Proper ((≡) ==> forall_relation (fun b : N∷Ty => (≡) ==> (≡)))
        (@env.snoc _ (fun b => Term Σ (type b)) Δ).

    Lemma term_orb_false_l [Σ] (b : Term Σ ty.bool) :
      term_binop bop.or (term_val ty.bool false) b ≡ b.
    Proof. intro ι; reflexivity. Qed.
    Lemma term_orb_false_r [Σ] (b : Term Σ ty.bool) :
      term_binop bop.or b (term_val ty.bool false) ≡ b.
    Proof. intro ι; apply orb_false_r. Qed.
    Lemma term_orb_true_l [Σ] (b : Term Σ ty.bool) :
      term_binop bop.or (term_val ty.bool true) b ≡ term_val ty.bool true.
    Proof. intro ι; reflexivity. Qed.
    Lemma term_orb_true_r [Σ] (b : Term Σ ty.bool) :
      term_binop bop.or b (term_val ty.bool true) ≡ term_val ty.bool true.
    Proof. intro ι; apply orb_true_r. Qed.
    Lemma term_negb_andb [Σ] (b1 b2 : Term Σ ty.bool) :
      term_unop uop.not (term_binop bop.and b1 b2) ≡
      term_binop bop.or (term_unop uop.not b1) (term_unop uop.not b2).
    Proof. intro ι; apply negb_andb. Qed.
    Lemma term_negb_orb [Σ] (b1 b2 : Term Σ ty.bool) :
      term_unop uop.not (term_binop bop.or b1 b2) ≡
      term_binop bop.and (term_unop uop.not b1) (term_unop uop.not b2).
    Proof. intro ι; apply negb_orb. Qed.
    Lemma term_negb_involutive [Σ] (t : Term Σ ty.bool) :
      term_unop uop.not (term_unop uop.not t) ≡ t.
    Proof. intro ι; apply negb_involutive. Qed.
    Lemma term_negb_val [Σ b] :
      term_unop uop.not (term_val (Σ:=Σ) ty.bool b) ≡ term_val ty.bool (negb b).
    Proof. easy. Qed.
    Lemma term_negb_relop [σ] (op : RelOp σ) [Σ] (t1 t2 : Term Σ σ) :
      term_unop uop.not (term_binop (bop.relop op) t1 t2) ≡ term_relop_neg op t1 t2.
    Proof. intro ι. symmetry. apply inst_term_relop_neg. Qed.

    Lemma term_eq_true_r [Σ] (t : Term Σ ty.bool) :
      term_binop (bop.relop bop.eq) t (term_val ty.bool true) ≡ t.
    Proof. intro ι. cbn. now destruct (inst t ι). Qed.

    Lemma term_eq_true_l [Σ] (t : Term Σ ty.bool) :
      term_binop (bop.relop bop.eq) (term_val ty.bool true) t ≡ t.
    Proof. intro ι. cbn. now destruct (inst t ι). Qed.

    Lemma term_eq_false_r [Σ] (t : Term Σ ty.bool) :
      term_binop (bop.relop bop.eq) t (term_val ty.bool false) ≡ term_not t.
    Proof. intro ι. cbn. now destruct (inst t ι). Qed.

    Lemma term_eq_false_l [Σ] (t : Term Σ ty.bool) :
      term_binop (bop.relop bop.eq) (term_val ty.bool false) t ≡ term_not t.
    Proof. intro ι. cbn. now destruct (inst t ι). Qed.

    Lemma term_eq_refl [Σ σ] (t : Term Σ σ) :
      term_eq t t ≡ term_val ty.bool true.
    Proof. intro ι; cbn. now apply bool_decide_true. Qed.

    Lemma term_eq_sym [Σ σ] (s t : Term Σ σ) :
      term_eq s t ≡ term_eq t s.
    Proof. intro ι; cbn. now apply bool_decide_ext. Qed.

    Lemma term_val_inl [Σ σ1 σ2] (v : Val σ1) :
      term_val (Σ := Σ) (ty.sum σ1 σ2) (inl v) ≡ term_inl (term_val σ1 v).
    Proof. easy. Qed.

    Lemma term_val_inr [Σ σ1 σ2] (v : Val σ2) :
      term_val (Σ := Σ) (ty.sum σ1 σ2) (inr v) ≡ term_inr (term_val σ2 v).
    Proof. easy. Qed.

    Lemma term_val_tuple [Σ σs] (vs : Val (ty.tuple σs)) :
      term_val (Σ := Σ) (ty.tuple σs) vs ≡ term_tuple (lift (envrec.to_env σs vs)).
    Proof. intro ι; cbn. now rewrite inst_lift, envrec.of_to_env. Qed.

    Lemma term_val_union [Σ U] (v : Val (ty.union U)) :
      term_val (Σ := Σ) (ty.union U) v ≡
      let (K, v') := unionv_unfold U v in term_union U K (term_val (unionk_ty U K) v').
    Proof.
      intro ι; cbn. rewrite <-(unionv_fold_unfold U v) at 1.
      now destruct unionv_unfold.
    Qed.

    Lemma term_val_record [Σ R] (v : Val (ty.record R)) :
      term_val (Σ := Σ) (ty.record R) v ≡ term_record R (lift (recordv_unfold R v)).
    Proof. intro ι; cbn. now rewrite inst_lift, recordv_fold_unfold. Qed.

    Lemma term_eq_pair [Σ σ1 σ2] (s1 t1 : Term Σ σ1) (s2 t2 : Term Σ σ2) :
      term_eq (term_pair s1 s2) (term_pair t1 t2) ≡ term_and (term_eq s1 t1) (term_eq s2 t2).
    Proof.
      intro ι; cbn. rewrite <-bool_decide_and. apply bool_decide_ext, pair_equal_spec.
    Qed.

    Lemma term_eq_cons [Σ σ] (s1 t1 : Term Σ σ) (s2 t2 : Term Σ (ty.list σ)) :
      term_eq (term_cons s1 s2) (term_cons t1 t2) ≡ term_and (term_eq s1 t1) (term_eq s2 t2).
    Proof. intro ι; cbn. rewrite <-bool_decide_and. apply bool_decide_ext, cons_inj. Qed.

    Lemma term_eq_cons_nil [Σ σ] (t1 : Term Σ σ) (t2 : Term Σ (ty.list σ)) :
      term_eq (term_cons t1 t2) (term_val (ty.list σ) nil) ≡ term_val ty.bool false.
    Proof. now intro ι. Qed.

    Lemma term_eq_bvapp [Σ m n] (s1 t1 : Term Σ (ty.bvec m)) (s2 t2 : Term Σ (ty.bvec n)) :
      term_eq (term_bvapp s1 s2) (term_bvapp t1 t2) ≡ term_and (term_eq s1 t1) (term_eq s2 t2).
    Proof. intro ι; cbn. rewrite <-bool_decide_and. apply bool_decide_ext, bv.app_inj. Qed.

    Lemma term_eq_bvcons [Σ n] (s1 t1 : Term Σ ty.bool) (s2 t2 : Term Σ (ty.bvec n)) :
      term_eq (term_bvcons s1 s2) (term_bvcons t1 t2) ≡ term_and (term_eq s1 t1) (term_eq s2 t2).
    Proof.
      intro ι; cbn - [bv.cons]. rewrite <-bool_decide_and. apply bool_decide_ext, bv.cons_inj.
    Qed.

    Lemma term_eq_inl [Σ σ1 σ2] (s t : Term Σ σ1) :
      term_eq (term_inl s : Term Σ (ty.sum σ1 σ2)) (term_inl t) ≡ term_eq s t.
    Proof. intro ι; cbn. apply bool_decide_ext, inl_inj. Qed.

    Lemma term_eq_inr [Σ σ1 σ2] (s t : Term Σ σ2) :
      term_eq (term_inr s : Term Σ (ty.sum σ1 σ2)) (term_inr t) ≡ term_eq s t.
    Proof. intro ι; cbn. apply bool_decide_ext, inr_inj. Qed.

    Lemma term_eq_inl_inr [Σ σ1 σ2] (s : Term Σ σ1) (t : Term Σ σ2) :
      term_eq (term_inl s) (term_inr t) ≡ term_val ty.bool false.
    Proof. now intro ι. Qed.

    Lemma term_eq_inr_inl [Σ σ1 σ2] (s : Term Σ σ2) (t : Term Σ σ1) :
      term_eq (term_inr s) (term_inl t) ≡ term_val ty.bool false.
    Proof. now intro ι. Qed.

    Lemma term_eq_not [Σ] (s t : Term Σ ty.bool) :
      term_eq (term_not s) t ≡ term_eq s (term_not t).
    Proof. intro ι; cbn. now destruct (inst s ι), (inst t ι). Qed.

    Lemma term_eq_neg [Σ] (s t : Term Σ ty.int) :
      term_eq (term_neg s) t ≡ term_eq s (term_neg t).
    Proof. intro ι; cbn. apply bool_decide_ext. Lia.lia. Qed.

    Lemma term_eq_signed_val [Σ n] (t : Term Σ (ty.bvec n)) (v : Val ty.int) :
      (- 2 ^ Z.of_nat n <= 2 * v < 2 ^ Z.of_nat n)%Z →
      term_eq (term_signed t) (term_val ty.int v) ≡ term_eq t (term_val (ty.bvec n) (bv.of_Z v)).
    Proof. intros Hv ι; cbn. apply bool_decide_ext. now rewrite bv.signed_eq_z. Qed.

    Lemma term_eq_signed_val_false [Σ n] (t : Term Σ (ty.bvec n)) (v : Val ty.int) :
      ¬ (- 2 ^ Z.of_nat n <= 2 * v < 2 ^ Z.of_nat n)%Z →
      term_eq (term_signed t) (term_val ty.int v) ≡ term_val ty.bool false.
    Proof.
      intros Hv ι; cbn. apply bool_decide_false. rewrite bv.signed_eq_z. tauto.
    Qed.

    Lemma term_eq_unsigned_val [Σ n] (t : Term Σ (ty.bvec n)) (v : Val ty.int) :
      (0 <= v < 2 ^ Z.of_nat n)%Z →
      term_eq (term_unsigned t) (term_val ty.int v) ≡ term_eq t (term_val (ty.bvec n) (bv.of_Z v)).
    Proof. intros Hv ι; cbn. apply bool_decide_ext. now rewrite bv.unsigned_eq_z. Qed.

    Lemma term_eq_unsigned_val_false [Σ n] (t : Term Σ (ty.bvec n)) (v : Val ty.int) :
      ¬ (0 <= v < 2 ^ Z.of_nat n)%Z →
      term_eq (term_unsigned t) (term_val ty.int v) ≡ term_val ty.bool false.
    Proof.
      intros Hv ι; cbn. apply bool_decide_false. rewrite bv.unsigned_eq_z. tauto.
    Qed.

    Lemma term_eq_tuple [Σ σs] (ss ts : Env (Term Σ) σs) :
      term_eq (term_tuple ss) (term_tuple ts) ≡ term_eqs_ctx ss ts.
    Proof.
      induction ss; env.destroy ts; cbn.
      - now intro ι.
      - rewrite <-IHss. intro ι; cbn.
        rewrite <-bool_decide_and. apply bool_decide_ext, pair_equal_spec.
    Qed.

    Lemma term_eq_union [Σ U] (K : unionk U) (s t : Term Σ (unionk_ty U K)) :
      term_eq (term_union U K s) (term_union U K t) ≡ term_eq s t.
    Proof.
      intro ι; cbn. apply bool_decide_ext. rewrite unionv_fold_inj.
      split; [apply Eqdep_dec.inj_pair2_eq_dec, eq_dec|now intros ->].
    Qed.

    Lemma term_eq_union_neq [Σ U] (K1 K2 : unionk U)
      (s : Term Σ (unionk_ty U K1)) (t : Term Σ (unionk_ty U K2)) :
      K1 ≠ K2 → term_eq (term_union U K1 s) (term_union U K2 t) ≡ term_val ty.bool false.
    Proof.
      intros HK ι; cbn. apply bool_decide_false.
      rewrite unionv_fold_inj. injection 1. congruence.
    Qed.

    Lemma term_eq_record [Σ R] (ss ts : NamedEnv (Term Σ) (recordf_ty R)) :
      term_eq (term_record R ss) (term_record R ts) ≡ term_eqs_nctx ss ts.
    Proof.
      intro ι; cbn.
      transitivity (bool_decide (inst ss ι = inst ts ι :> NamedEnv Val (recordf_ty R))).
      { apply bool_decide_ext, recordv_fold_inj. }
      generalize (recordf_ty R) ss ts; clear. intros Δ ss ts.
      induction ss; env.destroy ts; cbn; [easy|].
      rewrite <-IHss, <-bool_decide_and.
      apply bool_decide_ext, (env.inversion_eq_snoc (D := fun b => Val (type b))).
    Qed.

    Lemma term_not_or {Σ} {t1 t2 : Term Σ ty.bool} :
      term_not (term_binop bop.or t1 t2) ≡
        term_binop bop.and (term_not t1) (term_not t2).
    Proof. intro ι. cbn. now destruct (inst t1 ι), (inst t2 ι). Qed.

    Lemma term_not_and {Σ} {t1 t2 : Term Σ ty.bool} :
      term_not (term_binop bop.and t1 t2) ≡ term_binop bop.or (term_not t1) (term_not t2).
    Proof. intro ι; cbn. now destruct (inst t1 ι), (inst t2 ι). Qed.

    Lemma term_unop_val {Σ σ1 σ2} {op : UnOp σ1 σ2} {v1 : Val σ1} :
      term_unop (Σ := Σ) op (term_val _ v1) ≡ term_val _ (uop.eval op v1).
    Proof. now intro ι. Qed.

    Lemma term_binop_val {Σ σ1 σ2 σ3} {op : BinOp σ1 σ2 σ3} {v1 : Val σ1} {v2 : Val σ2} :
      term_binop (Σ := Σ) op (term_val _ v1) (term_val _ v2) ≡ term_val _ (bop.eval op v1 v2).
    Proof. now intro ι. Qed.

    Lemma term_plus_comm {Σ} {t1 t2} : term_binop (Σ := Σ) bop.plus t1 t2 ≡ term_binop (Σ := Σ) bop.plus t2 t1.
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma term_plus_zero_l {Σ} {t1} : term_binop (Σ := Σ) bop.plus (term_val ty.int 0%Z) t1 ≡ t1.
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma term_minus_plus_neg {Σ} {t1 t2} : term_binop (Σ := Σ) bop.minus t1 t2 ≡ term_binop bop.plus t1 (term_unop uop.neg t2).
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma term_plus_neg_inv {Σ} {t} : term_binop (Σ := Σ) bop.plus t (term_unop uop.neg t) ≡ term_val ty.int 0%Z.
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma term_plus_assoc {Σ} {t1 t2 t3} : term_binop (Σ := Σ) bop.plus t1 (term_binop bop.plus t2 t3) ≡ term_binop bop.plus (term_binop bop.plus t1 t2) t3.
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma term_times_comm {Σ} {t1 t2} : term_binop (Σ := Σ) bop.times t1 t2 ≡ term_binop (Σ := Σ) bop.times t2 t1.
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma term_times_one_l {Σ} {t1} : term_binop (Σ := Σ) bop.times (term_val ty.int 1%Z) t1 ≡ t1.
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma term_times_assoc {Σ} {t1 t2 t3} : term_binop (Σ := Σ) bop.times t1 (term_binop bop.times t2 t3) ≡ term_binop bop.times (term_binop bop.times t1 t2) t3.
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma term_times_plus_distrib_r {Σ} {t1 t2 t3} : term_binop (Σ := Σ) bop.times (term_binop bop.plus t2 t3) t1 ≡ term_binop bop.plus (term_binop bop.times t2 t1) (term_binop bop.times t3 t1).
    Proof. intro ι; cbn; now Lia.lia. Qed.

    Lemma Term_int_ring_theory {Σ} : ring_theory (term_val (Σ := Σ) ty.int 0%Z) (term_val ty.int 1%Z) (term_binop bop.plus) (term_binop bop.times) (term_binop bop.minus) (term_unop uop.neg) equiv.
    Proof.
      constructor; eauto using term_plus_zero_l, term_plus_assoc, term_plus_comm, term_times_one_l, term_times_assoc, term_times_comm, term_times_plus_distrib_r, term_minus_plus_neg, term_plus_neg_inv.
    Qed.

    Lemma Term_int_ring_eq_ext {Σ} : ring_eq_ext (term_binop (Σ := Σ) bop.plus) (term_binop bop.times) (term_unop uop.neg) base.equiv.
    Proof. constructor; typeclasses eauto. Qed.

    Section Term_bv_ring.
      Variable Σ : LCtx.
      Variable n : nat.
      Add Ring BitVector : (bv.ring_theory n).

      Lemma term_bvadd_comm {t1 t2} : term_binop (Σ := Σ) (bop.bvadd (n := n)) t1 t2 ≡ term_binop (Σ := Σ) bop.bvadd t2 t1.
      Proof. intro ι; cbn; now ring. Qed.

      Lemma term_bvadd_zero_l {t1} : term_binop (Σ := Σ) bop.bvadd (term_val (ty.bvec n) bv.zero) t1 ≡ t1.
      Proof. intro ι; cbn; now ring. Qed.

      Lemma term_bvsub_bvadd_neg {t1 t2} : term_binop (Σ := Σ) bop.bvsub t1 t2 ≡ term_binop bop.bvadd t1 (term_unop (uop.negate (n := n)) t2).
      Proof. intro ι; cbn; now ring. Qed.

      Lemma term_bvadd_neg_inv {t} : term_binop (Σ := Σ) bop.bvadd t (term_unop uop.negate t) ≡ term_val (ty.bvec n) bv.zero.
      Proof. intro ι; cbn; now ring. Qed.

      Lemma term_bvadd_assoc {t1 t2 t3} : term_binop (Σ := Σ) bop.bvadd t1 (term_binop bop.bvadd t2 t3) ≡ term_binop (bop.bvadd (n := n)) (term_binop bop.bvadd t1 t2) t3.
      Proof. intro ι; cbn; now ring. Qed.

      Lemma term_bvmul_comm {t1 t2} : term_binop (Σ := Σ) bop.bvmul t1 t2 ≡ term_binop (Σ := Σ) (bop.bvmul (n := n)) t2 t1.
      Proof. intro ι; cbn; now ring. Qed.

      Lemma term_bvmul_one_l {t1} : term_binop (Σ := Σ) bop.bvmul (term_val (ty.bvec n) bv.one) t1 ≡ t1.
      Proof. intro ι; cbn; now ring. Qed.

      Lemma term_bvmul_assoc {t1 t2 t3} : term_binop (Σ := Σ) bop.bvmul t1 (term_binop bop.bvmul t2 t3) ≡ term_binop (bop.bvmul (n := n)) (term_binop bop.bvmul t1 t2) t3.
      Proof. intro ι; cbn; now ring. Qed.

      Lemma term_bvmul_bvadd_distrib_r {t1 t2 t3} : term_binop (Σ := Σ) bop.bvmul (term_binop bop.bvadd t2 t3) t1 ≡ term_binop bop.bvadd (term_binop bop.bvmul t2 t1) (term_binop (bop.bvmul (n := n)) t3 t1).
      Proof. intro ι; cbn; now ring. Qed.

      Lemma Term_bv_ring_theory : ring_theory (term_val (Σ := Σ) (ty.bvec n) bv.zero) (term_val (ty.bvec n) bv.one) (term_binop bop.bvadd) (term_binop bop.bvmul) (term_binop bop.bvsub) (term_unop uop.negate) equiv.
      Proof.
        constructor; eauto using term_bvadd_zero_l, term_bvadd_assoc, term_bvadd_comm, term_bvmul_one_l, term_bvmul_assoc, term_bvmul_comm, term_bvmul_bvadd_distrib_r, term_bvsub_bvadd_neg, term_bvadd_neg_inv.
      Qed.

      Lemma Term_bv_ring_eq_ext : ring_eq_ext (term_binop (Σ := Σ) (bop.bvadd (n := n))) (term_binop bop.bvmul) (term_unop uop.negate) base.equiv.
      Proof. constructor; typeclasses eauto. Qed.

    End Term_bv_ring. 

  End SemanticEquivalence.
  #[export] Hint Rewrite term_orb_false_l term_orb_false_r term_orb_true_l term_orb_true_r : katamaran.
  #[export] Hint Rewrite term_negb_andb term_negb_orb term_negb_relop : katamaran.
  #[export] Hint Rewrite term_negb_involutive term_negb_val : katamaran.
  #[export] Hint Extern 0 (term_binop ?op _ _ ≡ term_binop ?op _ _) =>
      simple apply (proper_term_binop op) : katamaran.

  Section InstProp.

    Class InstProp (T : LCtx -> Type) : Type :=
      instprop : forall {Σ}, T Σ -> Valuation Σ -> Prop.
    Class InstPropSubst (T : LCtx -> Type) `{InstProp T, Subst T} : Prop :=
      instprop_subst : forall {Σ Σ'} (ζ : Sub Σ Σ') (ι : Valuation Σ') (t : T Σ),
          instprop (subst t ζ) ι <-> instprop t (inst ζ ι).
    #[global] Arguments instprop {T _ Σ} !_ ι.
    #[global] Arguments InstPropSubst T {_ _}.

    #[export] Instance instprop_option `{InstProp A} : InstProp (Option A) :=
      fun Σ o =>
        match o with
        | Some C => fun ι => instprop C ι
        | None   => fun _ => False
        end.

    #[export] Instance instprop_pair `{InstProp A, InstProp B} : InstProp (Pair A B) :=
      fun Σ '(a,b) ι => instprop a ι /\ instprop b ι.

    #[export] Instance instpropsubst_pair `{InstPropSubst A, InstPropSubst B} : InstPropSubst (Pair A B).
    Proof. hnf. intros ? ? ζ ι [a b]. apply and_iff_morphism; apply instprop_subst. Qed.

    #[export] Instance instprop_ctx `{InstProp A} : InstProp (fun Σ => Ctx (A Σ)) :=
      fix instprop_ctx {Σ} (xs : Ctx (A Σ)) (ι : Valuation Σ) : Prop :=
        match xs with
        | ctx.nil       => True
        | ctx.snoc xs x => instprop_ctx xs ι /\ instprop x ι
        end.

    #[export] Instance instpropsubst_ctx `{InstPropSubst A} : InstPropSubst (fun Σ => Ctx (A Σ)).
    Proof. intros ? ? ζ ι x. now induction x; cbn; [|apply and_iff_morphism]. Qed.

    Lemma instprop_nil `{InstProp A} {Σ} (ι : Valuation Σ) :
      instprop (@ctx.nil (A Σ)) ι <-> True.
    Proof. reflexivity. Qed.

    Lemma instprop_snoc `{InstProp A} {Σ} (ι : Valuation Σ) (xs : Ctx (A Σ)) (x : A Σ) :
      instprop (xs ▻ x) ι <-> instprop xs ι /\ instprop x ι.
    Proof. reflexivity. Qed.

    Lemma instprop_cat `{InstProp A} {Σ} (x y : Ctx (A Σ)) (ι : Valuation Σ) :
      instprop (x ▻▻ y) ι <->
        instprop x ι /\ instprop y ι.
    Proof. induction y; cbn; rewrite ?IHy; intuition. Qed.

  End InstProp.

  Section Utils.

    Definition term_get_val {Σ σ} (t : Term Σ σ) : option (Val σ) :=
      match t with
      | term_val _ v => Some v
      | _            => None
      end.

    Lemma term_get_val_spec {Σ σ} (s : Term Σ σ) :
      option.wlp
        (fun v => s = term_val _ v)
        (term_get_val s).
    Proof. destruct s; constructor; auto. Qed.

    Equations(noeqns) term_get_pair {Σ σ1 σ2} (t : Term Σ (ty.prod σ1 σ2)) :
      option (Term Σ σ1 * Term Σ σ2) :=
      term_get_pair (term_val _ (v1,v2))        := Some (term_val _ v1, term_val _ v2);
      term_get_pair (term_binop bop.pair t1 t2) := Some (t1, t2);
      term_get_pair _ := None.

    Lemma term_get_pair_spec {Σ σ1 σ2} (s : Term Σ (ty.prod σ1 σ2)) :
      option.wlp
        (fun '(t1,t2) =>
           forall ι : Valuation Σ,
             inst (T := fun Σ => Term Σ (ty.prod σ1 σ2)) (A := Val (ty.prod σ1 σ2)) s ι =
             (inst (A := Val σ1) t1 ι, inst (A := Val σ2) t2 ι))
        (term_get_pair s).
    Proof.
      dependent elimination s; cbn; try constructor; auto.
      - destruct v; constructor; auto.
      - dependent elimination op. constructor. reflexivity.
    Qed.

    Equations(noeqns) term_get_sum {Σ σ1 σ2} (t : Term Σ (ty.sum σ1 σ2)) :
      option (Term Σ σ1 + Term Σ σ2) :=
      term_get_sum (term_val _ (inl v))  := Some (inl (term_val _ v));
      term_get_sum (term_val _ (inr v))  := Some (inr (term_val _ v));
      term_get_sum (term_unop uop.inl t) := Some (inl t);
      term_get_sum (term_unop uop.inr t) := Some (inr t);
      term_get_sum _ := None.

    Lemma term_get_sum_spec {Σ σ1 σ2} (s : Term Σ (ty.sum σ1 σ2)) :
      option.wlp
        (fun s' => match s' with
                   | inl t => forall ι : Valuation Σ,
                       inst (T := fun Σ => Term Σ (ty.sum σ1 σ2)) (A := Val σ1 + Val σ2) s ι =
                       @inl (Val σ1) (Val σ2) (inst t ι)
                   | inr t => forall ι : Valuation Σ,
                       inst (T := fun Σ => Term Σ (ty.sum σ1 σ2)) (A := Val σ1 + Val σ2) s ι =
                       @inr (Val σ1) (Val σ2) (inst t ι)
                   end)
        (term_get_sum s).
    Proof.
      dependent elimination s; cbn; try constructor; auto.
      - destruct v; constructor; auto.
      - dependent elimination op0; cbn; constructor; auto.
    Qed.

    Equations(noeqns) term_get_list {Σ σ} (t : Term Σ (ty.list σ)) :
      option ((Term Σ σ * Term Σ (ty.list σ)) + unit) :=
      term_get_list (term_val _ []%list)       := Some (inr tt);
      term_get_list (term_val _ (cons x xs))   := Some (inl (term_val _ x , term_val (ty.list σ) xs));
      term_get_list (term_binop bop.cons x xs) := Some (inl (x , xs));
      term_get_list _                          := None.

    Lemma term_get_list_spec {Σ σ} (s : Term Σ (ty.list σ)) :
      option.wlp
        (fun s' => match s' with
                   | inl (x , xs) => forall ι : Valuation Σ,
                       inst (T := fun Σ => Term Σ (ty.list σ)) (A := list (Val σ)) s ι =
                         @cons (Val σ) (inst x ι) (inst (T := fun Σ => Term Σ (ty.list σ)) xs ι)
                   | inr _ => forall ι : Valuation Σ,
                       inst (T := fun Σ => Term Σ (ty.list σ)) (A := list (Val σ)) s ι = nil
                   end)
        (term_get_list s).
    Proof.
      dependent elimination s; cbn; try constructor; auto.
      - destruct v; constructor; auto.
      - dependent elimination op; cbn; try constructor; auto.
    Qed.

    Equations(noeqns) term_get_union {Σ U} (t : Term Σ (ty.union U)) :
      option { K : unionk U & Term Σ (unionk_ty U K) } :=
      term_get_union (term_val _ v)   :=
        Some (let (K, p) := unionv_unfold U v in existT K (term_val _ p));
      term_get_union (term_union K t) := Some (existT K t);
      term_get_union _ := None.

    Lemma term_get_union_spec {Σ U} (s : Term Σ (ty.union U)) :
      option.wlp
        (fun x : {K : unionk U & Term Σ (unionk_ty U K)} =>
           match x with
           | existT K t =>
             forall ι : Valuation Σ,
               inst (T := fun Σ => Term Σ (ty.union U)) (A := uniont U) s ι =
               unionv_fold U (@existT (unionk U) (fun K => Val (unionk_ty U K)) K (inst t ι)) :> Val (ty.union U)
           end)
        (term_get_union s).
    Proof.
      dependent elimination s; cbn; try constructor; auto.
      destruct (unionv_unfold U v) eqn:?. intros. cbn.
      now rewrite <- Heqs, unionv_fold_unfold.
    Qed.

    Equations(noeqns) term_get_record {R Σ} (t : Term Σ (ty.record R)) :
      option (NamedEnv (Term Σ) (recordf_ty R)) :=
    | term_val _ v     => (* We inlined lift here, so that user solvers that use
                             this operation are spared with a inst_lift rewrite
                             when pattern matching on symbolic records. *)
                          Some (env.map (fun _ v => term_val _ v) (recordv_unfold R v))
    | term_record R ts => Some ts
    | _                => None.

    Lemma term_get_record_spec {Σ R} (s : Term Σ (ty.record R)) :
      option.wlp
        (fun ts =>
           forall ι : Valuation Σ,
             inst (T := fun Σ => Term Σ (ty.record R)) (A := recordt R) s ι =
             recordv_fold R (inst (T := fun Σ => NamedEnv (fun τ => Term Σ τ) (recordf_ty R)) (A := NamedEnv Val (recordf_ty R)) ts ι))
        (term_get_record s).
    Proof.
      dependent elimination s; try constructor; auto. intros ι. cbn.
      change (v = recordv_fold R (inst (lift (recordv_unfold R v)) ι)).
      now rewrite inst_lift, recordv_fold_unfold.
    Qed.

    Equations(noeqns) term_get_tuple {σs Σ} (t : Term Σ (ty.tuple σs)) :
      option (Env (Term Σ) σs) :=
      (* term_get_tuple (term_val _ v)       := Some _; *)
      (* term_get_tuple (@term_tuple _ _ ts) := Some ts; *)
      term_get_tuple _ := None.

    Lemma term_get_tuple_spec {Σ σs} (s : Term Σ (ty.tuple σs)) :
      option.wlp
        (fun ts =>
           forall ι : Valuation Σ,
             inst (T := fun Σ => Term Σ (ty.tuple σs)) (A := Val (ty.tuple σs)) s ι =
             inst (term_tuple ts) ι)
        (term_get_tuple s).
    Proof.
      now constructor.
    Qed.

    Lemma term_get_pair_sound {Σ σ1 σ2} (t : Term Σ (ty.prod σ1 σ2)) :
      option.wlp (fun '(t1,t2) => t ≡ term_pair t1 t2) (term_get_pair t).
    Proof. destruct (term_get_pair_spec t) as [[t1 t2] H|]; constructor; exact H. Qed.

    Lemma term_get_sum_sound {Σ σ1 σ2} (t : Term Σ (ty.sum σ1 σ2)) :
      option.wlp
        (fun r => match r with
                  | inl t1 => t ≡ term_inl t1
                  | inr t2 => t ≡ term_inr t2
                  end)
        (term_get_sum t).
    Proof. destruct (term_get_sum_spec t) as [[t1|t2] H|]; constructor; exact H. Qed.

    Lemma term_get_list_sound {Σ σ} (t : Term Σ (ty.list σ)) :
      option.wlp
        (fun r => match r with
                  | inl (t1,t2) => t ≡ term_cons t1 t2
                  | inr _       => t ≡ term_val (ty.list σ) nil
                  end)
        (term_get_list t).
    Proof. destruct (term_get_list_spec t) as [[[t1 t2]|[]] H|]; constructor; exact H. Qed.

    Lemma term_get_union_sound {Σ U} (t : Term Σ (ty.union U)) :
      option.wlp (fun '(existT K t') => t ≡ term_union U K t') (term_get_union t).
    Proof. destruct (term_get_union_spec t) as [[K t'] H|]; constructor; exact H. Qed.

    Lemma term_get_record_sound {Σ R} (t : Term Σ (ty.record R)) :
      option.wlp (fun ts => t ≡ term_record R ts) (term_get_record t).
    Proof. destruct (term_get_record_spec t) as [ts H|]; constructor; exact H. Qed.

    Equations(noeqns) term_get_not {Σ} (t : Term Σ ty.bool) : option (Term Σ ty.bool) :=
    | term_unop uop.not t => Some t
    | _                   => None.

    Lemma term_get_not_sound {Σ} (t : Term Σ ty.bool) :
      option.wlp (fun t' => t ≡ term_not t') (term_get_not t).
    Proof. destruct t using Term_bool_case; now constructor. Qed.

    Definition term_get_bvapp' {Σ m n} k (t : Term Σ (ty.bvec k)) :
      m + n = k → option (Term Σ (ty.bvec m) * Term Σ (ty.bvec n)) :=
      Term_bvec_case
        (fun k _ => m + n = k → option (Term Σ (ty.bvec m) * Term Σ (ty.bvec n)))
        (fun (*var*) _ _ _ _ => None)
        (fun (*val*) _ _ _ => None)
        (fun (*bvadd*) _ _ _ _ => None)
        (fun (*bvsub*) _ _ _ _ => None)
        (fun (*bvmul*) _ _ _ _ => None)
        (fun (*bvand*) _ _ _ _ => None)
        (fun (*bvor*) _ _ _ _ => None)
        (fun (*bvxor*) _ _ _ _ => None)
        (fun (*shiftr*) _ _ _ _ _ => None)
        (fun (*shiftl*) _ _ _ _ _ => None)
        (fun (*bvapp*) m' n' =>
           match eq_dec m m' with
           | left em =>
               match em with
               | eq_refl =>
                   fun t1 t2 e =>
                     Some (t1, eq_rect_r (fun l => Term Σ (ty.bvec l)) t2
                                 (transparent.nat_add_cancel_l n n' m e))
               end
           | right _ => fun _ _ _ => None
           end)
        (fun (*bvcons*) _ _ _ _ => None)
        (fun (*update_vector_subrange*) _ _ _ _ _ _ _ => None)
        (fun (*bvnot*) _ _ _ => None)
        (fun (*negate*) _ _ _ => None)
        (fun (*sext*) _ _ _ _ _ => None)
        (fun (*zext*) _ _ _ _ _ => None)
        (fun (*get_slice_int*) _ _ _ => None)
        (fun (*truncate*) _ _ _ _ _ => None)
        (fun (*vector_subrange*) _ _ _ _ _ _ => None)
        (fun (*bvdrop*) _ _ _ _ => None)
        (fun (*bvtake*) _ _ _ _ => None)
        t.

    Definition term_get_bvapp {Σ m n} (t : Term Σ (ty.bvec (m + n))) :
      option (Term Σ (ty.bvec m) * Term Σ (ty.bvec n)) :=
      term_get_bvapp' t eq_refl.

    Lemma term_get_bvapp_sound {Σ m n} (t : Term Σ (ty.bvec (m + n))) :
      option.wlp (fun '(t1,t2) => t ≡ term_bvapp t1 t2) (term_get_bvapp t).
    Proof.
      enough (∀ k (t : Term Σ (ty.bvec k)) (e : m + n = k),
                 option.wlp
                   (fun '(t1,t2) => eq_rect_r (fun l => Term Σ (ty.bvec l)) t e ≡ term_bvapp t1 t2)
                   (term_get_bvapp' t e)) as H by apply (H _ t eq_refl).
      intros k t' e. destruct k, t' using Term_bvec_case; cbn; try constructor.
      destruct eq_dec as [<-|]; [|constructor].
      destruct transparent.nat_add_cancel_l, (uip eq_refl e). now constructor.
    Qed.

    Definition term_get_bvcons' {Σ n} k (t : Term Σ (ty.bvec k)) :
      S n = k → option (Term Σ ty.bool * Term Σ (ty.bvec n)) :=
      Term_bvec_case
        (fun k _ => S n = k → option (Term Σ ty.bool * Term Σ (ty.bvec n)))
        (fun (*var*) _ _ _ _ => None)
        (fun (*val*) _ _ _ => None)
        (fun (*bvadd*) _ _ _ _ => None)
        (fun (*bvsub*) _ _ _ _ => None)
        (fun (*bvmul*) _ _ _ _ => None)
        (fun (*bvand*) _ _ _ _ => None)
        (fun (*bvor*) _ _ _ _ => None)
        (fun (*bvxor*) _ _ _ _ => None)
        (fun (*shiftr*) _ _ _ _ _ => None)
        (fun (*shiftl*) _ _ _ _ _ => None)
        (fun (*bvapp*) _ _ _ _ _ => None)
        (fun (*bvcons*) n' t1 t2 e =>
           Some (t1, eq_rect_r (fun l => Term Σ (ty.bvec l)) t2 (eq_add_S n n' e)))
        (fun (*update_vector_subrange*) _ _ _ _ _ _ _ => None)
        (fun (*bvnot*) _ _ _ => None)
        (fun (*negate*) _ _ _ => None)
        (fun (*sext*) _ _ _ _ _ => None)
        (fun (*zext*) _ _ _ _ _ => None)
        (fun (*get_slice_int*) _ _ _ => None)
        (fun (*truncate*) _ _ _ _ _ => None)
        (fun (*vector_subrange*) _ _ _ _ _ _ => None)
        (fun (*bvdrop*) _ _ _ _ => None)
        (fun (*bvtake*) _ _ _ _ => None)
        t.

    Definition term_get_bvcons {Σ n} (t : Term Σ (ty.bvec (S n))) :
      option (Term Σ ty.bool * Term Σ (ty.bvec n)) :=
      term_get_bvcons' t eq_refl.

    Lemma term_get_bvcons_sound {Σ n} (t : Term Σ (ty.bvec (S n))) :
      option.wlp (fun '(t1,t2) => t ≡ term_bvcons t1 t2) (term_get_bvcons t).
    Proof.
      enough (∀ k (t : Term Σ (ty.bvec k)) (e : S n = k),
                 option.wlp
                   (fun '(t1,t2) => eq_rect_r (fun l => Term Σ (ty.bvec l)) t e ≡ term_bvcons t1 t2)
                   (term_get_bvcons' t e)) as H by apply (H _ t eq_refl).
      intros k t' e. destruct k, t' using Term_bvec_case; cbn; try constructor.
      dependent elimination e. now constructor.
    Qed.

  End Utils.

  Module Entailment.

    (* A preorder on path conditions. This encodes that either pc1 belongs to a
       longer symbolic execution path (or that it's the same path, but with
       potentially some constraints substituted away). *)
    Definition entails {A B} {IA : InstProp A} {IB : InstProp B}
      {Σ} (x : A Σ) (y : B Σ) : Prop :=
      forall (ι : Valuation Σ), instprop x ι -> instprop y ι.
    Definition bientails {A} {IA : InstProp A} {Σ} : relation (A Σ) :=
      fun x y => forall ι, instprop x ι <-> instprop y ι.

    Section WithA.
      Context `{IA : InstProp A} {Σ : LCtx}.
      Notation "(⊢)" := (@entails A A _ _ Σ).
      Notation "(⊣⊢)" := (@bientails A _ Σ).

      Definition entails_refl : Reflexive (⊢).
      Proof. now unfold Reflexive, entails. Qed.

      Definition entails_trans : Transitive (⊢).
      Proof. unfold Transitive, entails; eauto. Qed.

      #[export] Instance preorder_entails : PreOrder (⊢).
      Proof. split; auto using entails_refl, entails_trans. Qed.

      #[export] Instance equivalence_bientails : Equivalence (⊣⊢).
      Proof.
        unfold bientails. constructor; try easy.
        intros x y z xy yz ι. now transitivity (instprop y ι).
      Qed.

      #[export] Instance subrelation_bientails_entails :
        subrelation (⊣⊢) (⊢).
      Proof. intros x y xy ι. apply xy. Qed.

      #[export] Instance subrelation_bientails_flip_entails :
        subrelation (⊣⊢) (flip (⊢)).
      Proof. intros x y xy ι. apply xy. Qed.

      Definition Unsatisfiable (x : A Σ) : Prop :=
        forall ι : Valuation Σ, ~ instprop x ι.

      #[export] Instance proper_unsatisfiable_entails :
        Proper ((⊢) --> impl) Unsatisfiable.
      Proof. intros xs ys xys uxs ι H. apply (uxs ι), xys, H. Qed.

      #[export] Instance proper_unsatisfiable_bientails :
        Proper ((⊣⊢) ==> iff) Unsatisfiable.
      Proof.
        intros x y xy.
        split; apply proper_unsatisfiable_entails;
          intros ι; apply xy.
      Qed.

      Definition Valid (x : A Σ) : Prop :=
        forall ι : Valuation Σ, instprop x ι.

      #[export] Instance proper_valid_entails :
        Proper ((⊢) ==> impl) Valid.
      Proof. intros xs ys xys uxs ι. apply xys, (uxs ι). Qed.

      #[export] Instance proper_valid_bientails :
        Proper ((⊣⊢) ==> iff) Valid.
      Proof.
        intros x y xy.
        split; apply proper_valid_entails;
          intros ι; apply xy.
      Qed.

      #[export] Instance bientails_rewriterelation : RewriteRelation (@bientails A IA Σ). Qed.
    End WithA.

    #[global] Instance: Params (@entails) 5 := {}.
    #[global] Instance: Params (@bientails) 3 := {}.
    #[global] Instance: Params (@Unsatisfiable) 3 := {}.
    #[global] Instance: Params (@Valid) 3 := {}.

    #[global] Typeclasses Opaque entails.
    #[global] Typeclasses Opaque bientails.

    Notation "(⊢)" := entails.
    Infix "⊢" := entails.
    Notation "(⊢@{ A } )" := (entails (A:=A) (B:=A)) (only parsing).

    Notation "(⊣⊢)" := bientails.
    Infix "⊣⊢" := bientails.
    Notation "(⊣⊢@{ A } )" := (bientails (A:=A)) (only parsing).

    Lemma entails_nil `{InstProp A, InstProp B} {Σ} {x : A Σ} : x ⊢ @ctx.nil (B Σ).
    Proof. constructor. Qed.

    Lemma entails_cons `{InstProp A, InstProp B} {Σ} (x : A Σ) (ys : Ctx (B Σ)) (y : B Σ) :
      (x ⊢ ys) /\ (x ⊢ y) <-> (x ⊢ ys ▻ y).
    Proof. firstorder. Qed.

    Lemma proper_subst_entails `{InstPropSubst A, InstPropSubst B}
      {Σ1 Σ2} (ζ12 : Sub Σ1 Σ2) (x : A Σ1) (y : B Σ1) :
      (x ⊢ y) -> (subst x ζ12 ⊢ subst y ζ12).
    Proof. intros E ι. rewrite ?instprop_subst; eauto. Qed.

    #[export] Instance proper_snoc `{InstProp A} [Σ] :
      Proper ((⊣⊢) ==> (⊣⊢) ==> (⊣⊢)) (@ctx.snoc (A Σ)).
    Proof. intros C1 C2 HC F1 F2 HF ι. now apply and_iff_morphism. Qed.

    #[local] Instance proper_snoc_entails `{InstProp A} [Σ] :
      Proper ((⊢) ==> (⊢) ==> (⊢)) (@ctx.snoc (A Σ)).
    Proof.
      intros C1 C2 HC F1 F2 HF ι; cbn.
      apply and_impl_morphism; red; [apply HC|apply HF].
    Qed.

    #[local] Instance proper_some `[InstProp A] [Σ] :
      Proper ((⊣⊢) ==> (⊣⊢)) (@Some (A Σ)).
    Proof. intros xs ys Hxys. apply Hxys. Qed.

    Lemma snoc_cancel `{InstProp A} [Σ] (xs : Ctx (A Σ)) (x : A Σ) :
      Valid x -> xs ⊣⊢ xs ▻ x.
    Proof. intros vx ι; specialize (vx ι). cbn in *. intuition. Qed.

    Lemma unsatisfiable_snoc_l `{InstProp A} [Σ] (xs : Ctx (A Σ)) (x : A Σ) :
      Unsatisfiable xs -> Unsatisfiable (xs ▻ x).
    Proof. firstorder. Qed.

    Lemma unsatisfiable_snoc_r `{InstProp A} [Σ] (xs : Ctx (A Σ)) (x : A Σ) :
      Unsatisfiable x -> Unsatisfiable (xs ▻ x).
    Proof. firstorder. Qed.

    Lemma unsatisfiable_none_some `{InstProp A} [Σ] (x : A Σ) :
      Unsatisfiable x -> None ⊣⊢ Some x.
    Proof. firstorder. Qed.

    Lemma unsatisfiable_some_none `{InstProp A} [Σ] (x : A Σ) :
      Unsatisfiable x -> Some x ⊣⊢ None.
    Proof. firstorder. Qed.

    Lemma nil_l_valid `{InstProp A} [Σ] (xs : Ctx (A Σ)) :
      Valid xs -> [ctx] ⊣⊢ xs.
    Proof. firstorder. Qed.

    Lemma nil_r_valid `{InstProp A} [Σ] (xs : Ctx (A Σ)) :
      Valid xs -> xs ⊣⊢ [ctx].
    Proof. firstorder. Qed.

    Module tactics.

      Ltac mixin :=
          lazymatch goal with
          | |- ?x                 ⊣⊢ ?x                 => reflexivity
          | |- Some _             ⊣⊢ Some _             => apply @proper_some
          | |- ctx.snoc ctx.nil _ ⊣⊢ ctx.snoc ctx.nil _ => apply proper_snoc; [easy|]
          | |- None               ⊣⊢ Some _             => apply @unsatisfiable_none_some
          | |- [ctx]              ⊣⊢ _                  => apply nil_l_valid
          | |- Unsatisfiable (ctx.snoc ctx.nil _)       => apply unsatisfiable_snoc_r
          | |- match @term_get_val ?Σ ?σ ?v with _ => _ end ⊣⊢ _ =>
              destruct (@term_get_val_spec Σ σ v); subst; try progress cbn
          end.

    End tactics.

  End Entailment.

  (* In order to mitigate performance issues with representing indexed syntax, we *)
  (* erase symbolic terms and propositions to a non-indexed representation from which we *)
  (* can reconstruct the correct interpretation. *)
  (* More details in Propositions.v *)
  Class Erase (T : LCtx -> Type) (TE : Type) : Type :=
      erase : forall {Σ}, T Σ -> TE.

  #[export] Instance erase_Unit : Erase Unit unit := fun _ _ => tt.

  #[export] Instance erase_Const {T : Type} : Erase (Const T) T := fun _ t => t.

  #[export] Instance erase_Ctx `{Erase T TE} : Erase (fun Σ => Ctx (T Σ)) (list TE) :=
    fix er _ t :=
      match t with
      | [ctx] => []%list
      | ctx.snoc ts t => cons (erase t) (er _ ts)
      end.

  #[export] Instance erase_List `{Erase T TE} : Erase (fun Σ => list (T Σ)) (list TE) :=
    fix er _ t :=
      match t with
      | []%list => []%list
      | cons t ts => cons (erase t) (er _ ts)
      end.

  #[export] Instance erase_Term {σ} : Erase (fun Σ => Term Σ σ) (ETerm σ) := fun _ => erase_term.

  #[export] Instance EraseSStore {Γ} : Erase (fun Σ => SStore Γ Σ) (NamedEnv ETerm Γ) := fun _ => erase_SStore.

End InstantiationOn.
