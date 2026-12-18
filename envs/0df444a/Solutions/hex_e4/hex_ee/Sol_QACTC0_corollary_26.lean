-- Prove2me | solution 1 for QACTC0.corollary_26
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:16:36.746134+00:00
-- url     : https://prove2.me/submissions/23c3dc54-b2e9-4174-8b07-acece3fa6426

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

lemma binVal_surj (ℓ : ℕ) : Function.Surjective (binVal ℓ) := by
  intro k
  set f : Fin ℓ → Fin 2 := finFunctionFinEquiv.symm k with hf
  have hk : (k : ℕ) = ∑ i : Fin ℓ, (f i : ℕ) * 2 ^ (i : ℕ) := by
    have := finFunctionFinEquiv_apply f
    rw [hf, Equiv.apply_symm_apply] at this
    exact this
  refine ⟨fun j => decide (f (Fin.rev j) = 1), ?_⟩
  apply Fin.ext
  simp only [binVal]
  have hsum : (∑ j : Fin ℓ, if decide (f (Fin.rev j) = 1) = true then 2 ^ (ℓ - 1 - (j : ℕ)) else 0)
      = ∑ i : Fin ℓ, (f i : ℕ) * 2 ^ (i : ℕ) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, decide_eq_true_eq]
    have hi := i.isLt
    have h2 : ℓ - 1 - (ℓ - (i + 1)) = (i : ℕ) := by omega
    rw [h2]
    have hfi : (f i : ℕ) = 0 ∨ (f i : ℕ) = 1 := by have := (f i).isLt; omega
    rcases hfi with h0 | h1
    · have : f i ≠ 1 := by intro h; rw [h] at h0; simp at h0
      simp [this, h0]
    · have : f i = 1 := Fin.ext h1
      simp [this]
  rw [hsum, ← hk]
  exact Nat.mod_eq_of_lt k.isLt

/-- the address positions -/
def addrSet (ℓ : ℕ) : Set (Fin (2 ^ ℓ + ℓ)) := Set.range (Fin.natAdd (2 ^ ℓ))

lemma append_off (ℓ : ℕ) (x : Fin (2 ^ ℓ) → Bool) (a a' : Fin ℓ → Bool) (i : Fin (2 ^ ℓ + ℓ))
    (hi : i ∉ addrSet ℓ) : Fin.append x a i = Fin.append x a' i := by
  refine Fin.addCases (motive := fun i => i ∉ addrSet ℓ → Fin.append x a i = Fin.append x a' i)
    (fun i' _ => by simp [Fin.append_left]) (fun j hj => absurd ⟨j, rfl⟩ hj) i hi

lemma append_on (ℓ : ℕ) (x x' : Fin (2 ^ ℓ) → Bool) (a : Fin ℓ → Bool) (i : Fin (2 ^ ℓ + ℓ))
    (hi : i ∈ addrSet ℓ) : Fin.append x a i = Fin.append x' a i := by
  obtain ⟨j, rfl⟩ := hi
  simp [Fin.append_right]

lemma indFn_append (ℓ : ℕ) (x : Fin (2 ^ ℓ) → Bool) (a : Fin ℓ → Bool) :
    indFn ℓ (Fin.append x a) = x (binVal ℓ a) := by
  simp [indFn, Fin.append_left, Fin.append_right]

lemma Af_card_le (ℓ : ℕ) : (Af (A := addrSet ℓ)).card ≤ ℓ := by
  have : Af (A := addrSet ℓ) ⊆ Finset.univ.image (Fin.natAdd (2 ^ ℓ) : Fin ℓ → Fin (2 ^ ℓ + ℓ)) := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    obtain ⟨j, rfl⟩ := this
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  calc _ ≤ _ := Finset.card_le_card this
    _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_image_le
    _ = ℓ := by simp

theorem key_ineq (ℓ : ℕ) (Γ : BoolCircuit (2 ^ ℓ + ℓ)) (hG : Γ.UsesGates tcGates)
    (hcomp : Γ.Computes (indFn ℓ)) :
    2 ^ (2 ^ ℓ) ≤ (((Af (A := addrSet ℓ)).card + (Rf (Γ := Γ) (A := addrSet ℓ)).card) * Γ.fanout + 2) ^
      (Rf (Γ := Γ) (A := addrSet ℓ)).card * 2 := by
  set A := addrSet ℓ with hA
  set L := ((Af (A := A)).card + (Rf (Γ := Γ) (A := A)).card) * Γ.fanout with hLdef
  have hL : ∀ j, (Finset.univ.filter (fun p => Qp (Γ := Γ) (A := A) j p)).card ≤ L :=
    fun j => L_bound j
  let val : (Fin (2 ^ ℓ) → Bool) → (Fin ℓ → Bool) → Fin Γ.size → Bool :=
    fun x a => Classical.choose (hcomp (Fin.append x a))
  have hval : ∀ x a, Γ.IsEval (Fin.append x a) (val x a) ∧
      Γ.wireVal (Fin.append x a) (val x a) Γ.out = indFn ℓ (Fin.append x a) :=
    fun x a => Classical.choose_spec (hcomp (Fin.append x a))
  let a₀ : Fin ℓ → Bool := fun _ => false
  let τ : (Fin (2 ^ ℓ) → Bool) → ↥(Rf (Γ := Γ) (A := A)) → Fin (L + 2) := fun x j =>
    if h : ∃ t, Γ.fn j.1 = thFn _ t then
      ⟨min (h.choose - cnt (Γ := Γ) (A := A) (Fin.append x a₀) (val x a₀) j.1) (L + 1),
        by omega⟩
    else 0
  let oc : (Fin (2 ^ ℓ) → Bool) → Bool := fun x =>
    Γ.wireVal (Fin.append x a₀) (val x a₀) Γ.out
  let Φ : (Fin (2 ^ ℓ) → Bool) → (↥(Rf (Γ := Γ) (A := A)) → Fin (L + 2)) × Bool :=
    fun x => (τ x, oc x)
  -- step 1: non-address-dependent gates
  have step1 : ∀ x a j, j ∉ Rset Γ A → val x a j = val x a₀ j := fun x a =>
    indep (Γ := Γ) (A := A) _ _ (fun i hi => append_off ℓ x a a₀ i hi) _ _
      (hval x a).1 (hval x a₀).1
  -- step 2: counts
  have step2 : ∀ x a j, cnt (Γ := Γ) (A := A) (Fin.append x a) (val x a) j =
      cnt (Γ := Γ) (A := A) (Fin.append x a₀) (val x a₀) j := by
    intro x a j
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro p _
    have hw : ¬ Qp (Γ := Γ) (A := A) j p → Γ.wireVal (Fin.append x a) (val x a) ((Γ.srcs j).get p) =
        Γ.wireVal (Fin.append x a₀) (val x a₀) ((Γ.srcs j).get p) := by
      intro hq
      unfold Qp at hq
      generalize (Γ.srcs j).get p = s at hq
      cases s with
      | inl i => exact append_off ℓ x a a₀ i hq
      | inr j' => exact step1 x a j' hq
    constructor
    · rintro ⟨hq, h⟩; exact ⟨hq, by rw [← hw hq]; exact h⟩
    · rintro ⟨hq, h⟩; exact ⟨hq, by rw [hw hq]; exact h⟩
  have hΦ : Function.Injective Φ := by
    intro x x' hxx
    have hτ : τ x = τ x' := congrArg Prod.fst hxx
    have hoc : oc x = oc x' := congrArg Prod.snd hxx
    funext k
    obtain ⟨a, rfl⟩ := binVal_surj ℓ k
    rw [← indFn_append ℓ x a, ← indFn_append ℓ x' a, ← (hval x a).2, ← (hval x' a).2]
    -- R gates agree
    have hR : ∀ j, j ∈ Rset Γ A → val x a j = val x' a j := by
      apply mainR (Γ := Γ) (A := A) hG L hL _ _ (fun i hi => append_on ℓ x x' a i hi) _ _
        (hval x a).1 (hval x' a).1
      intro j hj h
      have hjR : j ∈ Rf (Γ := Γ) (A := A) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have e1 := congrArg (fun f => (f ⟨j, hjR⟩ : Fin (L + 2)).val) hτ
      simp only [τ, dif_pos h] at e1
      rw [step2 x a j, step2 x' a j]
      exact e1
    generalize ho : Γ.out = o
    cases o with
    | inl i =>
      by_cases hi : i ∈ A
      · exact append_on ℓ x x' a i hi
      · have e1 : oc x = Fin.append x a₀ i := by simp only [oc, ho]; rfl
        have e2 : oc x' = Fin.append x' a₀ i := by simp only [oc, ho]; rfl
        show Fin.append x a i = Fin.append x' a i
        rw [append_off ℓ x a a₀ i hi, append_off ℓ x' a a₀ i hi, ← e1, ← e2, hoc]
    | inr j =>
      by_cases hj : j ∈ Rset Γ A
      · exact hR j hj
      · have e1 : oc x = val x a₀ j := by simp only [oc, ho]; rfl
        have e2 : oc x' = val x' a₀ j := by simp only [oc, ho]; rfl
        show val x a j = val x' a j
        rw [step1 x a j hj, step1 x' a j hj, ← e1, ← e2, hoc]
  have hcard := Fintype.card_le_of_injective Φ hΦ
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_coe] at hcard
  exact hcard

end C26

open C26 in
/-- **Corollary 26** (arXiv:2601.03243v1, p. 23). Every constant-depth circuit over
`{¬, (Th_{≥k})_{k≥0}}` computing `Ind : {0,1}^n × {0,1}^{log n} → {0,1}` has fanout `n^{Ω(1)}`; stated
for `n = 2^ℓ`. -/
theorem solution :
    ∀ d : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ ℓ : ℕ, N ≤ 2 ^ ℓ →
      ∀ Γ : BoolCircuit (2 ^ ℓ + ℓ), Γ.UsesGates tcGates → Γ.DepthLE d →
        Γ.Computes (indFn ℓ) → ((2 ^ ℓ : ℕ) : ℝ) ^ ε ≤ Γ.fanout := by
  intro d
  set m := 4 * (d + 1) with hm
  set C : ℕ := 81 * 2 ^ (4 * (d + 1)) with hC
  have hev := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1:ℝ) < 8)
  have hC0 : (0:ℝ) < 1 / (C : ℝ) := by positivity
  obtain ⟨ℓ₀, hℓ₀⟩ := Filter.eventually_atTop.mp (hev.eventually (gt_mem_nhds hC0))
  refine ⟨1 / (m : ℝ), by positivity, 2 ^ (max ℓ₀ 1), ?_⟩
  intro ℓ hN Γ hG hd hcomp
  have hℓ : max ℓ₀ 1 ≤ ℓ := (Nat.pow_le_pow_iff_right (by norm_num)).mp hN
  by_contra hcon
  rw [not_le] at hcon
  have hFm : Γ.fanout ^ m < 2 ^ ℓ := by
    have h1 : (Γ.fanout : ℝ) ^ m < (((2 ^ ℓ : ℕ) : ℝ) ^ (1 / (m : ℝ))) ^ m :=
      pow_lt_pow_left₀ hcon (by positivity) (by omega)
    have h2 : (((2 ^ ℓ : ℕ) : ℝ) ^ (1 / (m : ℝ))) ^ m = ((2 ^ ℓ : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
        have : (m : ℝ) ≠ 0 := by positivity
        field_simp
      rw [this, Real.rpow_one]
    rw [h2] at h1
    exact_mod_cast h1
  have hCl : C * ℓ ^ 8 < 2 ^ (3 * ℓ) := by
    have h := hℓ₀ ℓ (le_trans (le_max_left _ _) hℓ)
    have h8 : (0:ℝ) < 8 ^ ℓ := by positivity
    have hCpos : (0:ℝ) < (C : ℝ) := by positivity
    rw [div_lt_div_iff₀ h8 hCpos] at h
    have : ((C * ℓ ^ 8 : ℕ) : ℝ) < ((2 ^ (3 * ℓ) : ℕ) : ℝ) := by
      push_cast
      rw [pow_mul]
      norm_num
      linarith
    exact_mod_cast this
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hRb := R_bound (Γ := Γ) (A := addrSet ℓ) d hd
  have hAf := Af_card_le ℓ
  have hkey := key_ineq ℓ Γ hG hcomp
  set F := Γ.fanout with hF
  set a := (Af (A := addrSet ℓ)).card with ha
  set r := (Rf (Γ := Γ) (A := addrSet ℓ)).card with hr
  set G := F + 1 with hG'
  set W := G ^ (d + 1) with hW
  have hGm : G ^ m ≤ 2 ^ m * 2 ^ ℓ := by
    have h1 : G ≤ 2 * max F 1 := by omega
    have h2 : (max F 1) ^ m ≤ 2 ^ ℓ := by
      rcases le_total F 1 with h | h
      · rw [max_eq_right h, one_pow]; exact Nat.one_le_two_pow
      · rw [max_eq_left h]; exact hFm.le
    calc G ^ m ≤ (2 * max F 1) ^ m := Nat.pow_le_pow_left h1 m
      _ = 2 ^ m * (max F 1) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * 2 ^ ℓ := Nat.mul_le_mul_left _ h2
  have hW4 : W ^ 4 ≤ 2 ^ m * 2 ^ ℓ := by
    have : W ^ 4 = G ^ m := by rw [hW, ← pow_mul, hm]; congr 1; ring
    rw [this]; exact hGm
  have hW1 : 1 ≤ W := Nat.one_le_pow _ _ (by omega)
  have hY : W * ℓ ^ 2 + 2 ≤ 2 ^ ℓ := by
    have hpos : 1 ≤ W * ℓ ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : W * ℓ ^ 2 + 2 ≤ 3 * (W * ℓ ^ 2) := by omega
    have h2 : (W * ℓ ^ 2 + 2) ^ 4 ≤ (2 ^ ℓ) ^ 4 := by
      calc (W * ℓ ^ 2 + 2) ^ 4 ≤ (3 * (W * ℓ ^ 2)) ^ 4 := Nat.pow_le_pow_left h1 4
        _ = 81 * W ^ 4 * ℓ ^ 8 := by ring
        _ ≤ 81 * (2 ^ m * 2 ^ ℓ) * ℓ ^ 8 := by gcongr
        _ = C * ℓ ^ 8 * 2 ^ ℓ := by rw [hC, hm]; ring
        _ ≤ 2 ^ (3 * ℓ) * 2 ^ ℓ := by gcongr
        _ = (2 ^ ℓ) ^ 4 := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h2
  have hGd : a + r ≤ G ^ d * ℓ := le_trans hRb (Nat.mul_le_mul_left _ hAf)
  have hbase : (a + r) * F + 2 ≤ 2 ^ ℓ := by
    have : (a + r) * F ≤ W * ℓ ^ 2 := by
      calc (a + r) * F ≤ G ^ d * ℓ * G := Nat.mul_le_mul hGd (by omega)
        _ = W * ℓ := by rw [hW, pow_succ]; ring
        _ ≤ W * ℓ ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    omega
  have hexp : ℓ * r + 1 < 2 ^ ℓ := by
    have : ℓ * r ≤ W * ℓ ^ 2 := by
      calc ℓ * r ≤ ℓ * (G ^ d * ℓ) := Nat.mul_le_mul_left _ (by omega)
        _ = G ^ d * ℓ ^ 2 := by ring
        _ ≤ W * ℓ ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have h4 : ((a + r) * F + 2) ^ r * 2 ≤ 2 ^ (ℓ * r + 1) := by
    calc ((a + r) * F + 2) ^ r * 2 ≤ (2 ^ ℓ) ^ r * 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase r)
      _ = 2 ^ (ℓ * r + 1) := by rw [← pow_mul, pow_succ]
  have h3 : 2 ^ (ℓ * r + 1) < 2 ^ (2 ^ ℓ) := Nat.pow_lt_pow_right (by norm_num) hexp
  omega
