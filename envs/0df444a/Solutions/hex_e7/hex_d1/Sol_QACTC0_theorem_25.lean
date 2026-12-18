-- Prove2me | solution 1 for QACTC0.theorem_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:33:28.923664+00:00
-- url     : https://prove2.me/submissions/671070ea-ca1d-431b-bf6d-37c0559a1793

import Mathlib
import Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GeoQAC GeoQAC.Supplement QACTC0

namespace C26

open Classical

instance instLawfulBEqSumC26 {α β : Type} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β] :
    LawfulBEq (α ⊕ β) where
  eq_of_beq := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (eq_of_beq (show (a == b) = true from h))
      | inr b => exact absurd h (by intro h'; cases h')
    | inr a =>
      cases b with
      | inl b => exact absurd h (by intro h'; cases h')
      | inr b => exact congrArg Sum.inr (eq_of_beq (show (a == b) = true from h))
  rfl := by
    intro a
    cases a with
    | inl a => exact (show (a == a) = true from beq_self_eq_true a)
    | inr a => exact (show (a == a) = true from beq_self_eq_true a)

lemma card_get_mem_le {γ : Type} [BEq γ] [LawfulBEq γ] [DecidableEq γ] (l : List γ) (U : Finset γ) :
    (Finset.univ.filter (fun p : Fin l.length => l.get p ∈ U)).card ≤ ∑ u ∈ U, l.count u := by
  induction l with
  | nil => simp
  | cons b l ih =>
    show (Finset.univ.filter (fun p : Fin (l.length + 1) => (b :: l).get p ∈ U)).card ≤ _
    rw [Fin.card_filter_univ_succ']
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.count_cons, Finset.sum_add_distrib, beq_iff_eq]
    rw [Finset.sum_ite_eq]
    simp only [List.get_eq_getElem] at ih
    by_cases hb : b ∈ U <;> simp only [hb, if_true, if_false] <;> omega

variable {n₀ : ℕ} (Γ : BoolCircuit n₀) (A : Set (Fin n₀))

/-- a wire is an address input or a gate of `S` -/
def srcOK (S : Set (Fin Γ.size)) : Fin n₀ ⊕ Fin Γ.size → Prop
  | Sum.inl i => i ∈ A
  | Sum.inr j => j ∈ S

/-- the gates depending on the address inputs (least set closed under the rule) -/
def Rset : Set (Fin Γ.size) :=
  {j | ∀ S : Set (Fin Γ.size), (∀ j', (∃ s ∈ Γ.srcs j', srcOK Γ A S s) → j' ∈ S) → j ∈ S}

variable {Γ A}

lemma R_intro (j : Fin Γ.size) (h : ∃ s ∈ Γ.srcs j, srcOK Γ A (Rset Γ A) s) : j ∈ Rset Γ A := by
  intro S hS
  apply hS
  obtain ⟨s, hs, hok⟩ := h
  refine ⟨s, hs, ?_⟩
  cases s with
  | inl i => exact hok
  | inr j' => exact hok S hS

lemma R_elim (j : Fin Γ.size) (h : j ∈ Rset Γ A) : ∃ s ∈ Γ.srcs j, srcOK Γ A (Rset Γ A) s := by
  let S' : Set (Fin Γ.size) := {j | ∃ s ∈ Γ.srcs j, srcOK Γ A (Rset Γ A) s}
  have hS' : ∀ j', (∃ s ∈ Γ.srcs j', srcOK Γ A S' s) → j' ∈ S' := by
    intro j' ⟨s, hs, hok⟩
    refine ⟨s, hs, ?_⟩
    cases s with
    | inl i => exact hok
    | inr j'' => exact R_intro j'' hok
  exact h S' hS'

/-- gates not depending on the address inputs do not see them -/
lemma indep (z z' : Fin n₀ → Bool) (hzz : ∀ i, i ∉ A → z i = z' i)
    (val val' : Fin Γ.size → Bool) (hv : Γ.IsEval z val) (hv' : Γ.IsEval z' val') :
    ∀ j, j ∉ Rset Γ A → val j = val' j := by
  have key : ∀ m : ℕ, ∀ j : Fin Γ.size, j.val = m → j ∉ Rset Γ A → val j = val' j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hjm hjR
      rw [hv j, hv' j]
      congr 1
      funext t
      have hmem : (Γ.srcs j).get t ∈ Γ.srcs j := List.get_mem _ _
      generalize hs : (Γ.srcs j).get t = s at hmem
      cases s with
      | inl i =>
        have hi : i ∉ A := fun hi => hjR (R_intro j ⟨_, hmem, hi⟩)
        exact hzz i hi
      | inr j' =>
        have hj'R : j' ∉ Rset Γ A := fun hj' => hjR (R_intro j ⟨_, hmem, hj'⟩)
        have hlt : j' < j := Γ.acyclic j j' hmem
        exact ih j'.val (by rw [← hjm]; exact hlt) j' rfl hj'R
  exact fun j => key j.val j rfl

/-- position `p` of gate `j` reads an address input or an address-dependent gate -/
def Qp (j : Fin Γ.size) (p : Fin (Γ.srcs j).length) : Prop :=
  srcOK Γ A (Rset Γ A) ((Γ.srcs j).get p)

/-- the number of true wires of gate `j` from address-independent sources -/
noncomputable def cnt (z : Fin n₀ → Bool) (val : Fin Γ.size → Bool) (j : Fin Γ.size) : ℕ :=
  (Finset.univ.filter (fun p => ¬ Qp (Γ := Γ) (A := A) j p ∧
    Γ.wireVal z val ((Γ.srcs j).get p) = true)).card

lemma split_card {m : ℕ} (P : Fin m → Prop) (w : Fin m → Bool) :
    (Finset.univ.filter (fun p => w p = true)).card =
      (Finset.univ.filter (fun p => P p ∧ w p = true)).card +
        (Finset.univ.filter (fun p => ¬ P p ∧ w p = true)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun p => w p = true))
    (p := fun p => P p)]
  simp only [Finset.filter_filter]
  congr 2 <;> ext p <;> simp [and_comm]

lemma mainR (hG : Γ.UsesGates tcGates) (L : ℕ)
    (hL : ∀ j, (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p)).card ≤ L)
    (z z' : Fin n₀ → Bool) (hzz : ∀ i, i ∈ A → z i = z' i)
    (val val' : Fin Γ.size → Bool) (hv : Γ.IsEval z val) (hv' : Γ.IsEval z' val')
    (hth : ∀ j, j ∈ Rset Γ A → ∀ h : ∃ t, Γ.fn j = thFn _ t,
      min (h.choose - cnt (Γ := Γ) (A := A) z val j) (L + 1) =
        min (h.choose - cnt (Γ := Γ) (A := A) z' val' j) (L + 1)) :
    ∀ j, j ∈ Rset Γ A → val j = val' j := by
  have key : ∀ m : ℕ, ∀ j : Fin Γ.size, j.val = m → j ∈ Rset Γ A → val j = val' j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hjm hjR
      -- wires from good positions agree
      have hgood : ∀ p : Fin (Γ.srcs j).length, Qp (Γ := Γ) (A := A) j p →
          Γ.wireVal z val ((Γ.srcs j).get p) = Γ.wireVal z' val' ((Γ.srcs j).get p) := by
        intro p hp
        have hmem : (Γ.srcs j).get p ∈ Γ.srcs j := List.get_mem _ _
        unfold Qp at hp
        generalize hs : (Γ.srcs j).get p = s at hmem hp
        cases s with
        | inl i => exact hzz i hp
        | inr j' =>
          have hlt : j' < j := Γ.acyclic j j' hmem
          exact ih j'.val (by rw [← hjm]; exact hlt) j' rfl hp
      rcases hG j with hneg | hth'
      · obtain ⟨hlen, hfn⟩ := hneg
        rw [hv j, hv' j, hfn]
        show (!(Γ.wireVal z val ((Γ.srcs j).get ⟨0, by omega⟩))) =
          !(Γ.wireVal z' val' ((Γ.srcs j).get ⟨0, by omega⟩))
        congr 1
        apply hgood
        obtain ⟨s, hs, hok⟩ := R_elim j hjR
        obtain ⟨p, hp⟩ := List.mem_iff_get.mp hs
        have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by have := p.isLt; omega)
        unfold Qp
        rw [← hp0, hp]
        exact hok
      · have hspec := hth'.choose_spec
        set T := hth'.choose with hT
        have hmin := hth j hjR hth'
        rw [← hT] at hmin
        rw [hv j, hv' j, hspec]
        simp only [thFn, hammingWeight]
        rw [split_card (fun p => Qp (Γ := Γ) (A := A) j p),
          split_card (P := fun p => Qp (Γ := Γ) (A := A) j p)
            (w := fun t => Γ.wireVal z' val' ((Γ.srcs j).get t))]
        have ha : (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p ∧
              Γ.wireVal z val ((Γ.srcs j).get p) = true)) =
            (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p ∧
              Γ.wireVal z' val' ((Γ.srcs j).get p) = true)) := by
          apply Finset.filter_congr
          intro p _
          constructor
          · rintro ⟨hq, hw⟩; exact ⟨hq, by rw [← hgood p hq]; exact hw⟩
          · rintro ⟨hq, hw⟩; exact ⟨hq, by rw [hgood p hq]; exact hw⟩
        rw [ha]
        have hle : (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p ∧
              Γ.wireVal z' val' ((Γ.srcs j).get p) = true)).card ≤ L :=
          le_trans (Finset.card_le_card (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1)) (hL j)
        unfold cnt at hmin
        generalize (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p ∧
              Γ.wireVal z' val' ((Γ.srcs j).get p) = true)).card = a at hle ⊢
        generalize (Finset.univ.filter (fun p => ¬ Qp (Γ := Γ) (A := A) j p ∧
              Γ.wireVal z val ((Γ.srcs j).get p) = true)).card = c at hmin ⊢
        generalize (Finset.univ.filter (fun p => ¬ Qp (Γ := Γ) (A := A) j p ∧
              Γ.wireVal z' val' ((Γ.srcs j).get p) = true)).card = c' at hmin ⊢
        apply decide_eq_decide.mpr
        omega
  exact fun j => key j.val j rfl

lemma outWires_le (u : Fin n₀ ⊕ Fin Γ.size) : Γ.outWires u ≤ Γ.fanout :=
  Finset.le_sup (f := Γ.outWires) (Finset.mem_univ u)

lemma sum_count_le (U : Finset (Fin n₀ ⊕ Fin Γ.size)) (J : Finset (Fin Γ.size)) :
    ∑ j ∈ J, ∑ u ∈ U, (Γ.srcs j).count u ≤ U.card * Γ.fanout := by
  calc ∑ j ∈ J, ∑ u ∈ U, (Γ.srcs j).count u
      ≤ ∑ j, ∑ u ∈ U, (Γ.srcs j).count u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ u ∈ U, Γ.outWires u := by rw [Finset.sum_comm]; rfl
    _ ≤ ∑ u ∈ U, Γ.fanout := Finset.sum_le_sum (fun u _ => outWires_le u)
    _ = U.card * Γ.fanout := by rw [Finset.sum_const, smul_eq_mul]

lemma card_pos_le (U : Finset (Fin n₀ ⊕ Fin Γ.size)) (J : Finset (Fin Γ.size))
    (hJ : ∀ j ∈ J, ∃ s ∈ Γ.srcs j, s ∈ U) : J.card ≤ U.card * Γ.fanout := by
  calc J.card = ∑ j ∈ J, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ j ∈ J, ∑ u ∈ U, (Γ.srcs j).count u := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨s, hs, hsU⟩ := hJ j hj
        calc 1 ≤ (Γ.srcs j).count s := List.count_pos_iff.mpr hs
          _ ≤ ∑ u ∈ U, (Γ.srcs j).count u :=
            Finset.single_le_sum (f := fun u => (Γ.srcs j).count u) (fun _ _ => Nat.zero_le _) hsU
    _ ≤ U.card * Γ.fanout := sum_count_le U J

/-- address positions as a finset -/
noncomputable def Af : Finset (Fin n₀) := Finset.univ.filter (· ∈ A)
/-- address-dependent gates as a finset -/
noncomputable def Rf : Finset (Fin Γ.size) := Finset.univ.filter (· ∈ Rset Γ A)

lemma level_bound (lev : Fin Γ.size → ℕ)
    (hlev : ∀ j j' : Fin Γ.size, Sum.inr j' ∈ Γ.srcs j → lev j' < lev j) (l : ℕ) :
    ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j = l)).card ≤
      ((Af (A := A)).card + ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j < l)).card) *
        Γ.fanout := by
  rw [← Finset.card_disjSum]
  apply card_pos_le
  intro j hj
  simp only [Rf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨s, hs, hok⟩ := R_elim j hj.1
  refine ⟨s, hs, ?_⟩
  cases s with
  | inl i =>
    simp only [Finset.inl_mem_disjSum, Af, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hok
  | inr j' =>
    simp only [Finset.inr_mem_disjSum, Rf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hok, hj.2 ▸ hlev j j' hs⟩

lemma cumul (lev : Fin Γ.size → ℕ) (hlev1 : ∀ j, 1 ≤ lev j)
    (hlev : ∀ j j' : Fin Γ.size, Sum.inr j' ∈ Γ.srcs j → lev j' < lev j) :
    ∀ l : ℕ, (Af (A := A)).card + ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j ≤ l)).card ≤
      (Γ.fanout + 1) ^ l * (Af (A := A)).card := by
  intro l
  induction l with
  | zero =>
    have : ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j ≤ 0)) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h; have := hlev1 j; omega
    rw [this]; simp
  | succ l ih =>
    have hsub : ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j ≤ l + 1)) ⊆
        ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j ≤ l)) ∪
          ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j = l + 1)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_union] at hj ⊢
      rcases hj with ⟨h1, h2⟩
      by_cases h : lev j ≤ l
      · left; exact ⟨h1, h⟩
      · right; exact ⟨h1, by omega⟩
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 := level_bound (Γ := Γ) (A := A) lev hlev (l + 1)
    have heq : ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j < l + 1)) =
        ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j ≤ l)) := by
      ext j; simp only [Finset.mem_filter, Nat.lt_succ_iff]
    rw [heq] at h2
    calc (Af (A := A)).card + ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j ≤ l + 1)).card
        ≤ ((Af (A := A)).card + ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j ≤ l)).card) *
            (Γ.fanout + 1) := by nlinarith
      _ ≤ (Γ.fanout + 1) ^ l * (Af (A := A)).card * (Γ.fanout + 1) :=
          Nat.mul_le_mul_right _ ih
      _ = (Γ.fanout + 1) ^ (l + 1) * (Af (A := A)).card := by ring

lemma R_bound (d : ℕ) (hd : Γ.DepthLE d) :
    (Af (A := A)).card + (Rf (Γ := Γ) (A := A)).card ≤ (Γ.fanout + 1) ^ d * (Af (A := A)).card := by
  obtain ⟨lev, hlev1, hlev⟩ := hd
  have h := cumul (Γ := Γ) (A := A) lev (fun j => (hlev1 j).1) hlev d
  have : ((Rf (Γ := Γ) (A := A)).filter (fun j => lev j ≤ d)) = Rf (Γ := Γ) (A := A) := by
    apply Finset.filter_true_of_mem; intro j _; exact (hlev1 j).2
  rw [this] at h; exact h

lemma L_bound (j : Fin Γ.size) :
    (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p)).card ≤
      ((Af (A := A)).card + (Rf (Γ := Γ) (A := A)).card) * Γ.fanout := by
  set U := (Af (A := A)).disjSum (Rf (Γ := Γ) (A := A)) with hU
  have hsub : (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p)) ⊆
      (Finset.univ.filter (fun p => (Γ.srcs j).get p ∈ U)) := by
    intro p hp
    have hp' : srcOK Γ A (Rset Γ A) ((Γ.srcs j).get p) := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    generalize (Γ.srcs j).get p = s at hp'
    cases s with
    | inl i =>
      rw [hU, Finset.inl_mem_disjSum]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩
    | inr j' =>
      rw [hU, Finset.inr_mem_disjSum]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'⟩
  have hfib : (Finset.univ.filter (fun p => (Γ.srcs j).get p ∈ U)).card ≤
      ∑ u ∈ U, (Γ.srcs j).count u := card_get_mem_le _ _
  have := sum_count_le (Γ := Γ) U {j}
  rw [Finset.sum_singleton] at this
  rw [← Finset.card_disjSum]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := hfib
    _ ≤ _ := this


lemma card_true_eq {γ : Type} [BEq γ] [LawfulBEq γ] [DecidableEq γ] (l : List γ) (U : Finset γ)
    (w : γ → Bool) :
    (Finset.univ.filter (fun p : Fin l.length => l.get p ∈ U ∧ w (l.get p) = true)).card =
      ∑ u ∈ U, if w u = true then l.count u else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    show (Finset.univ.filter (fun p : Fin (l.length + 1) =>
      (b :: l).get p ∈ U ∧ w ((b :: l).get p) = true)).card = _
    rw [Fin.card_filter_univ_succ']
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.count_cons, beq_iff_eq]
    simp only [List.get_eq_getElem] at ih
    rw [ih]
    have : ∀ u, (if w u = true then List.count u l + (if b = u then 1 else 0) else 0) =
        (if w u = true then List.count u l else 0) +
          (if b = u then (if w u = true then 1 else 0) else 0) := by
      intro u; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_add_distrib, Finset.sum_ite_eq]
    by_cases hb : b ∈ U <;> by_cases hw : w b = true <;> simp [hb, hw] <;> omega

/-! ### Small codes -/

/-- a code: gate kinds (capped threshold or negation), wire counts, output -/
abbrev Code (k M L : ℕ) : Type :=
  (Fin M → Option (Fin (L + 2))) × (Fin M → Fin k ⊕ Fin M → Fin (L + 1)) × ((Fin k ⊕ Fin M) ⊕ Bool)

variable {k M L : ℕ}

def codeSum (c : Code k M L) (x : Fin k → Bool) (v : Fin M → Bool) (i : Fin M) : ℕ :=
  (∑ i' : Fin k, if x i' = true then (c.2.1 i (Sum.inl i')).val else 0) +
    ∑ m' : Fin M, if v m' = true then (c.2.1 i (Sum.inr m')).val else 0

def codeRule (c : Code k M L) (x : Fin k → Bool) (v : Fin M → Bool) (i : Fin M) : Bool :=
  match c.1 i with
  | none => !(decide (1 ≤ codeSum c x v i))
  | some τ => decide (τ.val ≤ codeSum c x v i)

def codeOut (c : Code k M L) (x : Fin k → Bool) (v : Fin M → Bool) : Bool :=
  match c.2.2 with
  | Sum.inl (Sum.inl i) => x i
  | Sum.inl (Sum.inr m) => v m
  | Sum.inr b => b

def CodeValid (c : Code k M L) : Prop := ∀ i m' : Fin M, ¬ m' < i → (c.2.1 i (Sum.inr m')).val = 0

def CodeComputes (c : Code k M L) (g : (Fin k → Bool) → Bool) : Prop :=
  CodeValid c ∧ ∀ x, ∃ v : Fin M → Bool, (∀ i, v i = codeRule c x v i) ∧ codeOut c x v = g x

lemma code_unique (c : Code k M L) (hc : CodeValid c) (x : Fin k → Bool) (v v' : Fin M → Bool)
    (hv : ∀ i, v i = codeRule c x v i) (hv' : ∀ i, v' i = codeRule c x v' i) : v = v' := by
  have key : ∀ m : ℕ, ∀ i : Fin M, i.val = m → v i = v' i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i him
      have hs : codeSum c x v i = codeSum c x v' i := by
        unfold codeSum
        congr 1
        apply Finset.sum_congr rfl
        intro m' _
        by_cases hlt : m' < i
        · rw [ih m'.val (by rw [← him]; exact hlt) m' rfl]
        · rw [hc i m' hlt]; simp
      rw [hv i, hv' i]
      unfold codeRule
      rw [hs]
  funext i
  exact key i.val i rfl

lemma code_fun_unique (c : Code k M L) (g g' : (Fin k → Bool) → Bool)
    (h : CodeComputes c g) (h' : CodeComputes c g') : g = g' := by
  funext x
  obtain ⟨v, hv, hout⟩ := h.2 x
  obtain ⟨v', hv', hout'⟩ := h'.2 x
  have := code_unique c h.1 x v v' hv hv'
  rw [← hout, ← hout', this]

lemma count_le_of_ok {n₀ : ℕ} {Γ : BoolCircuit n₀} {A : Set (Fin n₀)} (j : Fin Γ.size)
    (u : Fin n₀ ⊕ Fin Γ.size) (hu : srcOK Γ A (Rset Γ A) u) :
    (Γ.srcs j).count u ≤ (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p)).card := by
  have h := card_true_eq (Γ.srcs j) {u} (fun _ => true)
  simp only [Finset.sum_singleton, if_true] at h
  rw [← h]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp ⊢
  unfold Qp
  rw [hp.1]
  exact hu

lemma exists_code (d F : ℕ) (Γ : BoolCircuit k) (hG : Γ.UsesGates tcGates) (hd : Γ.DepthLE d)
    (hF : Γ.fanout ≤ F) (g : (Fin k → Bool) → Bool) (hcomp : Γ.Computes g) :
    ∃ M : Fin ((F + 1) ^ d * k + 1), ∃ c : Code k M ((F + 1) ^ d * k * F), CodeComputes c g := by
  set A : Set (Fin k) := Set.univ with hA
  set Lmax := (F + 1) ^ d * k * F with hLmax
  have hAf : (Af (A := A)).card = k := by simp [Af, hA]
  have hRb := R_bound (Γ := Γ) (A := A) d hd
  rw [hAf] at hRb
  have hpow : (Γ.fanout + 1) ^ d ≤ (F + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hRk : k + (Rf (Γ := Γ) (A := A)).card ≤ (F + 1) ^ d * k :=
    le_trans hRb (Nat.mul_le_mul_right _ hpow)
  have hM : (Rf (Γ := Γ) (A := A)).card < (F + 1) ^ d * k + 1 := by omega
  have hQ : ∀ j, (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p)).card ≤ Lmax := by
    intro j
    have := L_bound (Γ := Γ) (A := A) j
    rw [hAf] at this
    calc _ ≤ _ := this
      _ ≤ (F + 1) ^ d * k * F := Nat.mul_le_mul hRk hF
  set R := Rf (Γ := Γ) (A := A) with hR
  have hmemR : ∀ j, j ∈ R ↔ j ∈ Rset Γ A := by
    intro j; simp [hR, Rf]
  let e : Fin R.card ≃o ↥R := R.orderIsoOfFin rfl
  let x₀ : Fin k → Bool := fun _ => false
  let val₀ := Classical.choose (hcomp x₀)
  have hval₀ : Γ.IsEval x₀ val₀ ∧ Γ.wireVal x₀ val₀ Γ.out = g x₀ := Classical.choose_spec (hcomp x₀)
  let lift : Fin k ⊕ Fin R.card → Fin k ⊕ Fin Γ.size :=
    Sum.elim Sum.inl (fun m => Sum.inr (e m).1)
  let kind : Fin R.card → Option (Fin (Lmax + 2)) := fun i =>
    if h : ∃ t, Γ.fn (e i).1 = thFn _ t then
      some ⟨min (h.choose - cnt (Γ := Γ) (A := A) x₀ val₀ (e i).1) (Lmax + 1), by omega⟩
    else none
  let wires : Fin R.card → Fin k ⊕ Fin R.card → Fin (Lmax + 1) := fun i u =>
    ⟨min ((Γ.srcs (e i).1).count (lift u)) Lmax, by omega⟩
  let out : (Fin k ⊕ Fin R.card) ⊕ Bool :=
    match Γ.out with
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr j => if hj : j ∈ R then Sum.inl (Sum.inr (e.symm ⟨j, hj⟩)) else Sum.inr (val₀ j)
  refine ⟨⟨R.card, hM⟩, (kind, wires, out), ?_, ?_⟩
  · -- validity
    intro i m' hnot
    show min ((Γ.srcs (e i).1).count (Sum.inr (e m').1)) Lmax = 0
    have : (Γ.srcs (e i).1).count (Sum.inr (e m').1) = 0 := by
      by_contra hne
      have hmem : Sum.inr (e m').1 ∈ Γ.srcs (e i).1 :=
        List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
      have hlt : (e m').1 < (e i).1 := Γ.acyclic _ _ hmem
      have : m' < i := e.lt_iff_lt.mp hlt
      exact hnot this
    rw [this]; simp
  · intro x
    let val := Classical.choose (hcomp x)
    have hval : Γ.IsEval x val ∧ Γ.wireVal x val Γ.out = g x := Classical.choose_spec (hcomp x)
    have hconst : ∀ j, j ∉ Rset Γ A → val j = val₀ j :=
      indep (Γ := Γ) (A := A) x x₀ (fun i hi => absurd (Set.mem_univ i) hi) val val₀ hval.1 hval₀.1
    refine ⟨fun i => val (e i).1, ?_, ?_⟩
    · intro i
      set j := (e i).1 with hj
      have hjR : j ∈ Rset Γ A := (hmemR j).mp (e i).2
      -- the code sum equals the number of true good wires
      have hsum : codeSum (kind, wires, out) x (fun i => val (e i).1) i =
          (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p ∧
            Γ.wireVal x val ((Γ.srcs j).get p) = true)).card := by
        have hfil : (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p ∧
              Γ.wireVal x val ((Γ.srcs j).get p) = true)) =
            (Finset.univ.filter (fun p => (Γ.srcs j).get p ∈ (Finset.univ : Finset (Fin k)).disjSum R ∧
              Γ.wireVal x val ((Γ.srcs j).get p) = true)) := by
          apply Finset.filter_congr
          intro p _
          unfold Qp
          generalize (Γ.srcs j).get p = s
          cases s with
          | inl i' => simp [srcOK, hA]
          | inr j' => simp [srcOK, hmemR]
        rw [hfil, card_true_eq, Finset.sum_disjSum]
        unfold codeSum
        congr 1
        · apply Finset.sum_congr rfl
          intro i' _
          have hle := le_trans (count_le_of_ok (Γ := Γ) (A := A) j (Sum.inl i') (by simp [srcOK, hA]))
            (hQ j)
          simp only [BoolCircuit.wireVal, wires, lift, Sum.elim_inl]
          rw [min_eq_left hle]
          by_cases hx : x i' = true <;> simp [hx]
        · rw [← Finset.sum_coe_sort R]
          rw [← Equiv.sum_comp e.toEquiv]
          apply Finset.sum_congr rfl
          intro m' _
          have hle := le_trans (count_le_of_ok (Γ := Γ) (A := A) j (Sum.inr (e m').1)
            ((hmemR _).mp (e m').2)) (hQ j)
          simp only [BoolCircuit.wireVal, wires, lift, Sum.elim_inr, OrderIso.coe_toEquiv]
          rw [min_eq_left hle]
          by_cases hx : val (e m').1 = true <;> simp [hx]
      rcases hG j with hneg | hth'
      · -- negation
        obtain ⟨hlen, hfn⟩ := hneg
        have hkind : kind i = none := by
          simp only [kind]
          rw [dif_neg]
          rintro ⟨t, ht⟩
          rw [← hj] at ht
          have h1 := congrFun hfn (fun _ => true)
          have h2 := congrFun hfn (fun _ => false)
          rw [ht] at h1 h2
          simp [thFn, hammingWeight] at h1 h2
          omega
        show val j = codeRule (kind, wires, out) x (fun i => val (e i).1) i
        unfold codeRule
        simp only [hkind]
        rw [hsum, hval.1 j, hfn]
        show (!(Γ.wireVal x val ((Γ.srcs j).get ⟨0, by omega⟩))) = _
        congr 1
        obtain ⟨s, hs, hok⟩ := R_elim j hjR
        obtain ⟨p, hp⟩ := List.mem_iff_get.mp hs
        have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by have := p.isLt; omega)
        have hQ0 : Qp (Γ := Γ) (A := A) j ⟨0, by omega⟩ := by
          unfold Qp; rw [← hp0, hp]; exact hok
        have hfilt : (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p ∧
            Γ.wireVal x val ((Γ.srcs j).get p) = true)) =
            if Γ.wireVal x val ((Γ.srcs j).get ⟨0, by omega⟩) = true then
              {⟨0, by omega⟩} else ∅ := by
          ext q
          have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by have := q.isLt; omega)
          subst hq0
          split_ifs with hw
          · constructor
            · intro _; exact Finset.mem_singleton_self _
            · intro _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ0, hw⟩
          · constructor
            · intro h; exact absurd (Finset.mem_filter.mp h).2.2 hw
            · intro h; exact absurd h (Finset.notMem_empty _)
        rw [hfilt]
        split_ifs with hw
        · rw [Finset.card_singleton, hw]; rfl
        · rw [Finset.card_empty]; simpa using hw
      · -- threshold
        have hspec := hth'.choose_spec
        set T := hth'.choose with hT
        have hkind : kind i = some ⟨min (T - cnt (Γ := Γ) (A := A) x₀ val₀ j) (Lmax + 1), by omega⟩ := by
          simp only [kind]
          rw [dif_pos hth']
        show val j = codeRule (kind, wires, out) x (fun i => val (e i).1) i
        unfold codeRule
        simp only [hkind]
        rw [hsum, hval.1 j, hspec]
        simp only [thFn, hammingWeight]
        rw [split_card (fun p => Qp (Γ := Γ) (A := A) j p)]
        have hc : (Finset.univ.filter (fun p => ¬ Qp (Γ := Γ) (A := A) j p ∧
            Γ.wireVal x val ((Γ.srcs j).get p) = true)).card = cnt (Γ := Γ) (A := A) x₀ val₀ j := by
          unfold cnt
          congr 1
          apply Finset.filter_congr
          intro p _
          have hw : ¬ Qp (Γ := Γ) (A := A) j p → Γ.wireVal x val ((Γ.srcs j).get p) =
              Γ.wireVal x₀ val₀ ((Γ.srcs j).get p) := by
            intro hq
            unfold Qp at hq
            generalize (Γ.srcs j).get p = s at hq
            cases s with
            | inl i' => exact absurd (Set.mem_univ i') hq
            | inr j' => exact hconst j' hq
          constructor
          · rintro ⟨hq, h⟩; exact ⟨hq, by rw [← hw hq]; exact h⟩
          · rintro ⟨hq, h⟩; exact ⟨hq, by rw [hw hq]; exact h⟩
        rw [hc]
        have hle : (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p ∧
            Γ.wireVal x val ((Γ.srcs j).get p) = true)).card ≤ Lmax :=
          le_trans (Finset.card_le_card (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1)) (hQ j)
        apply decide_eq_decide.mpr
        omega
    · -- output
      rw [← hval.2]
      show codeOut (kind, wires, out) x (fun i => val (e i).1) = Γ.wireVal x val Γ.out
      unfold codeOut
      simp only [out]
      generalize Γ.out = o
      cases o with
      | inl i => rfl
      | inr j =>
        by_cases hj : j ∈ R
        · simp only [dif_pos hj, BoolCircuit.wireVal]
          rw [OrderIso.apply_symm_apply]
        · simp only [dif_neg hj, BoolCircuit.wireVal]
          exact (hconst j (fun h => hj ((hmemR j).mpr h))).symm

/-- functions computed by depth-`d` threshold circuits of fanout at most `F` -/
def Good (k d F : ℕ) : Set ((Fin k → Bool) → Bool) :=
  {g | ∃ Γ : BoolCircuit k, Γ.UsesGates tcGates ∧ Γ.DepthLE d ∧ Γ.fanout ≤ F ∧ Γ.Computes g}

noncomputable def GoodF (k d F : ℕ) : Finset ((Fin k → Bool) → Bool) :=
  Finset.univ.filter (· ∈ Good k d F)

lemma card_code (k M L : ℕ) :
    Fintype.card (Code k M L) = (L + 3) ^ M * ((L + 1) ^ (k + M)) ^ M * (k + M + 2) := by
  simp [Code, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_sum]
  ring

lemma code_bound (k M L B Mm : ℕ) (hM : M ≤ Mm) (hB1 : L + 3 ≤ B) (hB2 : k + Mm + 2 ≤ B) :
    Fintype.card (Code k M L) ≤ B ^ (Mm + (k + Mm) * Mm + 1) := by
  rw [card_code]
  have hB : 1 ≤ B := by omega
  have h1 : (L + 3) ^ M ≤ B ^ Mm :=
    le_trans (Nat.pow_le_pow_left hB1 M) (Nat.pow_le_pow_right hB hM)
  have h2 : ((L + 1) ^ (k + M)) ^ M ≤ B ^ ((k + Mm) * Mm) := by
    rw [← pow_mul]
    exact le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right hB (Nat.mul_le_mul (by omega) hM))
  have h3 : k + M + 2 ≤ B := by omega
  calc (L + 3) ^ M * ((L + 1) ^ (k + M)) ^ M * (k + M + 2)
      ≤ B ^ Mm * B ^ ((k + Mm) * Mm) * B := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = B ^ (Mm + (k + Mm) * Mm + 1) := by rw [pow_add, pow_add, pow_one]

lemma good_card (k d F : ℕ) :
    (GoodF k d F).card ≤ ((F + 1) ^ d * k * F + k + (F + 1) ^ d * k + 3) ^
      ((F + 1) ^ d * k + (k + (F + 1) ^ d * k) * ((F + 1) ^ d * k) + 2) := by
  set Mm := (F + 1) ^ d * k with hMm
  set Lm := (F + 1) ^ d * k * F with hLm
  set B := Lm + k + Mm + 3 with hB
  have hφ : ∀ g : ↥(GoodF k d F), ∃ M : Fin (Mm + 1), ∃ c : Code k M Lm, CodeComputes c g.1 := by
    intro g
    have hg : g.1 ∈ Good k d F := (Finset.mem_filter.mp g.2).2
    obtain ⟨Γ, hG, hd, hF, hc⟩ := hg
    exact exists_code d F Γ hG hd hF g.1 hc
  let φ : ↥(GoodF k d F) → (Σ M : Fin (Mm + 1), Code k M Lm) := fun g =>
    ⟨Classical.choose (hφ g), Classical.choose (Classical.choose_spec (hφ g))⟩
  have hφspec : ∀ g, CodeComputes (φ g).2 g.1 := fun g =>
    Classical.choose_spec (Classical.choose_spec (hφ g))
  have hinj : Function.Injective φ := by
    intro g g' h
    have h1 := hφspec g
    have h2 := hφspec g'
    rw [h] at h1
    exact Subtype.ext (code_fun_unique _ _ _ h1 h2)
  have hcard := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_coe] at hcard
  refine le_trans hcard ?_
  rw [Fintype.card_sigma]
  calc ∑ M : Fin (Mm + 1), Fintype.card (Code k M Lm)
      ≤ ∑ _M : Fin (Mm + 1), B ^ (Mm + (k + Mm) * Mm + 1) := by
        apply Finset.sum_le_sum
        intro M _
        exact code_bound k M Lm B Mm (by omega) (by omega) (by omega)
    _ = (Mm + 1) * B ^ (Mm + (k + Mm) * Mm + 1) := by simp
    _ ≤ B * B ^ (Mm + (k + Mm) * Mm + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = B ^ (Mm + (k + Mm) * Mm + 2) := by ring

lemma good_card2 (k d F : ℕ) (hk : 1 ≤ k) :
    (GoodF k d F).card ≤ 2 ^ (20 * ((F + 1) ^ (d + 1) * k) ^ 3) := by
  have h := good_card k d F
  set W := (F + 1) ^ (d + 1) * k with hW
  have hpos : 1 ≤ (F + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have hW1 : 1 ≤ W := by
    have : 1 ≤ (F + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hMm : (F + 1) ^ d * k ≤ W := by
    rw [hW, pow_succ]
    have : (F + 1) ^ d * k * 1 ≤ (F + 1) ^ d * k * (F + 1) := Nat.mul_le_mul_left _ (by omega)
    calc (F + 1) ^ d * k = (F + 1) ^ d * k * 1 := by ring
      _ ≤ (F + 1) ^ d * k * (F + 1) := this
      _ = (F + 1) ^ d * (F + 1) * k := by ring
  have hLm : (F + 1) ^ d * k * F ≤ W := by
    rw [hW, pow_succ]
    calc (F + 1) ^ d * k * F ≤ (F + 1) ^ d * k * (F + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (F + 1) ^ d * (F + 1) * k := by ring
  have hk' : k ≤ W := by
    calc k = 1 * k := by ring
      _ ≤ (F + 1) ^ (d + 1) * k := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
  have hB : (F + 1) ^ d * k * F + k + (F + 1) ^ d * k + 3 ≤ 2 ^ (W + 3) := by
    have := Nat.lt_two_pow_self (n := W)
    rw [pow_add]
    omega
  have hE : (F + 1) ^ d * k + (k + (F + 1) ^ d * k) * ((F + 1) ^ d * k) + 2 ≤ 5 * W ^ 2 := by
    have h1 : (k + (F + 1) ^ d * k) * ((F + 1) ^ d * k) ≤ (W + W) * W :=
      Nat.mul_le_mul (by omega) hMm
    nlinarith
  calc (GoodF k d F).card ≤ _ := h
    _ ≤ (2 ^ (W + 3)) ^ ((F + 1) ^ d * k + (k + (F + 1) ^ d * k) * ((F + 1) ^ d * k) + 2) :=
        Nat.pow_le_pow_left hB _
    _ ≤ (2 ^ (W + 3)) ^ (5 * W ^ 2) := Nat.pow_le_pow_right (Nat.one_le_two_pow) hE
    _ = 2 ^ ((W + 3) * (5 * W ^ 2)) := by rw [← pow_mul]
    _ ≤ 2 ^ (20 * W ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- the largest admissible fanout for depth `d` -/
noncomputable def Fd (n d : ℕ) : ℕ := Nat.findGreatest (fun F => F ^ (4 * (d + 1)) < n) n

noncomputable def Sn (n D : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (D + 1), (GoodF (Nat.log 2 n) d (Fd n d)).card

noncomputable def Dn (n : ℕ) : ℕ := Nat.findGreatest (fun D => Sn n D < 2 ^ (2 ^ Nat.log 2 n)) n

noncomputable def Un (n : ℕ) : Finset ((Fin (Nat.log 2 n) → Bool) → Bool) :=
  (Finset.range (Dn n + 1)).biUnion (fun d => GoodF (Nat.log 2 n) d (Fd n d))

noncomputable def fsel (n : ℕ) : (Fin (Nat.log 2 n) → Bool) → Bool :=
  if h : ∃ g, g ∉ Un n then Classical.choose h else fun _ => false

lemma exists_out (n : ℕ) (h : Sn n (Dn n) < 2 ^ (2 ^ Nat.log 2 n)) : ∃ g, g ∉ Un n := by
  by_contra hcon
  push Not at hcon
  have h1 : (Finset.univ : Finset ((Fin (Nat.log 2 n) → Bool) → Bool)) ⊆ Un n :=
    fun g _ => hcon g
  have h2 := Finset.card_le_card h1
  have h3 : (Un n).card ≤ Sn n (Dn n) := Finset.card_biUnion_le
  rw [Finset.card_univ] at h2
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
  omega

lemma fanout_pow_lt (n m F : ℕ) (hm : m ≠ 0) (h : (F : ℝ) < (n : ℝ) ^ (1 / (m : ℝ))) :
    F ^ m < n := by
  have h1 : (F : ℝ) ^ m < ((n : ℝ) ^ (1 / (m : ℝ))) ^ m :=
    pow_lt_pow_left₀ h (by positivity) hm
  have h2 : ((n : ℝ) ^ (1 / (m : ℝ))) ^ m = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      field_simp
    rw [this, Real.rpow_one]
  rw [h2] at h1
  exact_mod_cast h1

lemma le_Fd (n d F : ℕ) (h : F ^ (4 * (d + 1)) < n) : F ≤ Fd n d := by
  apply Nat.le_findGreatest
  · rcases Nat.eq_zero_or_pos F with h0 | h0
    · omega
    · exact le_trans (Nat.le_self_pow (by omega) _) h.le
  · exact h

end C26

open C26 in
/-- **Theorem 25** (arXiv:2601.03243v1, p. 23). There is a function `f : {0,1}^{log n} → {0,1}` such
that every constant-depth circuit over `{¬, (Th_{≥k})_{k≥0}}` computing `f` has fanout `n^{Ω(1)}`:
one family `f` (chosen first) such that for every depth `d` there are `ε > 0` and `N` with fanout
`≥ n^ε` for every depth-`d` threshold circuit computing `f n`, `n ≥ N`. `log n = ⌊log₂ n⌋`. -/
theorem solution :
    ∃ f : (n : ℕ) → (Fin (Nat.log 2 n) → Bool) → Bool, ∀ d : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ Γ : BoolCircuit (Nat.log 2 n),
        Γ.UsesGates tcGates → Γ.DepthLE d → Γ.Computes (f n) → (n : ℝ) ^ ε ≤ Γ.fanout := by
  refine ⟨fsel, ?_⟩
  intro d
  set m := 4 * (d + 1) with hm
  set C : ℕ := 21 ^ 4 * (d + 1) ^ 4 * 2 ^ (12 * (d + 1)) * 8 with hC
  have hev := tendsto_pow_const_div_const_pow_of_one_lt 12 (by norm_num : (1:ℝ) < 2)
  have hC0 : (0:ℝ) < 1 / (C : ℝ) := by positivity
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hev.eventually (gt_mem_nhds hC0))
  refine ⟨1 / (m : ℝ), by positivity, max (2 ^ (max k₀ 1)) (d + 1), ?_⟩
  intro n hN Γ hG hd hcomp
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 n = k := ⟨_, rfl⟩
  have hn1 : 2 ^ (max k₀ 1) ≤ n := le_trans (le_max_left _ _) hN
  have hdn : d + 1 ≤ n := le_trans (le_max_right _ _) hN
  have hkk : max k₀ 1 ≤ k := hk ▸ Nat.le_log_of_pow_le (by norm_num) hn1
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hkk
  have hnpos : 0 < n := by omega
  have hnlt : n < 2 ^ (k + 1) := hk ▸ Nat.lt_pow_succ_log_self (by norm_num) n
  -- C k^12 < 2^k
  have hCk : C * k ^ 12 < 2 ^ k := by
    have h := hk₀ k (le_trans (le_max_left _ _) hkk)
    have h8 : (0:ℝ) < 2 ^ k := by positivity
    have hCpos : (0:ℝ) < (C : ℝ) := by positivity
    rw [div_lt_div_iff₀ h8 hCpos] at h
    have : ((C * k ^ 12 : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- each depth d' ≤ d contributes at most 2^(2^k - (d+1))
  have hterm : ∀ d' ∈ Finset.range (d + 1),
      (GoodF (Nat.log 2 n) d' (Fd n d')).card ≤ 2 ^ (2 ^ k - (d + 1)) := by
    intro d' hd'
    rw [hk]
    have hd'd : d' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd')
    set F := Fd n d' with hFdef
    have hFspec : F ^ (4 * (d' + 1)) < n := by
      have := Nat.findGreatest_spec (P := fun F => F ^ (4 * (d' + 1)) < n) (m := 0) (n := n)
        (Nat.zero_le _) (by simp; omega)
      exact this
    set W := (F + 1) ^ (d' + 1) * k with hW
    have hW1 : 1 ≤ W := by
      have : 1 ≤ (F + 1) ^ (d' + 1) := Nat.one_le_pow _ _ (by omega)
      simpa using Nat.mul_le_mul this hk1
    have hG4 : (F + 1) ^ (4 * (d' + 1)) ≤ 2 ^ (4 * (d' + 1)) * n := by
      have h1 : F + 1 ≤ 2 * max F 1 := by omega
      have h2 : (max F 1) ^ (4 * (d' + 1)) ≤ n := by
        rcases le_total F 1 with h | h
        · rw [max_eq_right h, one_pow]; omega
        · rw [max_eq_left h]; exact hFspec.le
      calc (F + 1) ^ (4 * (d' + 1)) ≤ (2 * max F 1) ^ (4 * (d' + 1)) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ (4 * (d' + 1)) * (max F 1) ^ (4 * (d' + 1)) := mul_pow _ _ _
        _ ≤ 2 ^ (4 * (d' + 1)) * n := Nat.mul_le_mul_left _ h2
    have hW4 : W ^ 4 ≤ 2 ^ (4 * (d + 1)) * 2 ^ (k + 1) * k ^ 4 := by
      have e1 : W ^ 4 = (F + 1) ^ (4 * (d' + 1)) * k ^ 4 := by
        rw [hW, mul_pow, ← pow_mul]; ring_nf
      rw [e1]
      have h2 : 2 ^ (4 * (d' + 1)) ≤ 2 ^ (4 * (d + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (F + 1) ^ (4 * (d' + 1)) * k ^ 4 ≤ 2 ^ (4 * (d' + 1)) * n * k ^ 4 :=
            Nat.mul_le_mul_right _ hG4
        _ ≤ 2 ^ (4 * (d + 1)) * 2 ^ (k + 1) * k ^ 4 := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul h2 hnlt.le
    have hmain : 20 * W ^ 3 + (d + 1) < 2 ^ k := by
      have hV : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ hW1
      have h1 : 20 * W ^ 3 + (d + 1) ≤ 21 * (d + 1) * W ^ 3 := by
        generalize W ^ 3 = V at hV ⊢
        have a1 : 20 * V ≤ 20 * ((d + 1) * V) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        have a2 : d + 1 ≤ (d + 1) * V := Nat.le_mul_of_pos_right _ hV
        calc 20 * V + (d + 1) ≤ 20 * ((d + 1) * V) + (d + 1) * V := by omega
          _ = 21 * (d + 1) * V := by ring
      have hW4' : W ^ 4 ≤ 2 ^ (4 * (d + 1)) * (2 * 2 ^ k) * k ^ 4 := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        rw [← this]; exact hW4
      have hCk' : 21 ^ 4 * (d + 1) ^ 4 * (2 ^ (4 * (d + 1))) ^ 3 * 8 * k ^ 12 < 2 ^ k := by
        have : C = 21 ^ 4 * (d + 1) ^ 4 * (2 ^ (4 * (d + 1))) ^ 3 * 8 := by
          rw [hC, show 12 * (d + 1) = 4 * (d + 1) * 3 by ring, pow_mul]
        rw [← this]; exact hCk
      have hBpos : 0 < 2 ^ k := by positivity
      have h2 : (20 * W ^ 3 + (d + 1)) ^ 4 < (2 ^ k) ^ 4 := by
        generalize 2 ^ (4 * (d + 1)) = A at hW4' hCk'
        generalize 2 ^ k = B at hW4' hCk' hBpos ⊢
        calc (20 * W ^ 3 + (d + 1)) ^ 4 ≤ (21 * (d + 1) * W ^ 3) ^ 4 := Nat.pow_le_pow_left h1 4
          _ = 21 ^ 4 * (d + 1) ^ 4 * (W ^ 4) ^ 3 := by ring
          _ ≤ 21 ^ 4 * (d + 1) ^ 4 * (A * (2 * B) * k ^ 4) ^ 3 := by gcongr
          _ = (21 ^ 4 * (d + 1) ^ 4 * A ^ 3 * 8 * k ^ 12) * B ^ 3 := by ring
          _ < B * B ^ 3 := Nat.mul_lt_mul_of_pos_right hCk' (pow_pos hBpos 3)
          _ = B ^ 4 := by ring
      exact (Nat.pow_lt_pow_iff_left (by norm_num)).mp h2
    calc (GoodF k d' F).card ≤ 2 ^ (20 * W ^ 3) := good_card2 k d' F hk1
      _ ≤ 2 ^ (2 ^ k - (d + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS : Sn n d < 2 ^ (2 ^ Nat.log 2 n) := by
    rw [hk]
    have h2k : d + 1 ≤ 2 ^ k := by
      have hdC : d + 1 ≤ C := by
        rw [hC]
        calc d + 1 ≤ (d + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
          _ ≤ 21 ^ 4 * (d + 1) ^ 4 := Nat.le_mul_of_pos_left _ (by norm_num)
          _ ≤ 21 ^ 4 * (d + 1) ^ 4 * 2 ^ (12 * (d + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ 21 ^ 4 * (d + 1) ^ 4 * 2 ^ (12 * (d + 1)) * 8 := Nat.le_mul_of_pos_right _ (by norm_num)
      calc d + 1 ≤ C := hdC
        _ ≤ C * k ^ 12 := Nat.le_mul_of_pos_right _ (pow_pos hk1 12)
        _ ≤ 2 ^ k := hCk.le
    calc Sn n d = ∑ d' ∈ Finset.range (d + 1), (GoodF (Nat.log 2 n) d' (Fd n d')).card := rfl
      _ ≤ ∑ _d' ∈ Finset.range (d + 1), 2 ^ (2 ^ k - (d + 1)) := Finset.sum_le_sum hterm
      _ = (d + 1) * 2 ^ (2 ^ k - (d + 1)) := by simp
      _ < 2 ^ (d + 1) * 2 ^ (2 ^ k - (d + 1)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity)
      _ = 2 ^ (2 ^ k) := by rw [← pow_add, show d + 1 + (2 ^ k - (d + 1)) = 2 ^ k by omega]
  have hdD : d ≤ Dn n := Nat.le_findGreatest (by omega) hS
  have hSD : Sn n (Dn n) < 2 ^ (2 ^ Nat.log 2 n) :=
    Nat.findGreatest_spec (P := fun D => Sn n D < 2 ^ (2 ^ Nat.log 2 n)) (m := d) (n := n)
      (by omega) hS
  have hex := exists_out n hSD
  have hfout : fsel n ∉ Un n := by
    unfold fsel
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  -- the fanout bound
  by_contra hcon
  rw [not_le] at hcon
  have hFm : Γ.fanout ^ (4 * (d + 1)) < n := fanout_pow_lt n (4 * (d + 1)) Γ.fanout (by omega) hcon
  have hFle : Γ.fanout ≤ Fd n d := le_Fd n d Γ.fanout hFm
  apply hfout
  unfold Un
  rw [Finset.mem_biUnion]
  refine ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le hdD), ?_⟩
  unfold GoodF
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Γ, hG, hd, hFle, hcomp⟩
