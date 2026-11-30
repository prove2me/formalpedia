-- Prove2me | solution 1 for PhyloCSP.theorem_7_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:41.195453+00:00
-- url     : https://prove2.me/submissions/3203c9ea-cfbd-4831-8b21-00675adb708f

import Mathlib
import Definitions.hex_1c.hex_35.Def_PhyloCSP_IsFraisseLimit
import Definitions.hex_8a.hex_ac.Def_PhyloCSP_fraisseRel

set_option autoImplicit false

namespace PhyloCSP.F74Aux

open PhyloCSP

/-! ## Part 1: the ultrametric `rr` on finite subsets of `ℚ` -/

/-- `rr A B = min (A △ B)`, the first coordinate where `A` and `B` differ (`⊤` if equal). -/
def rr (A B : Finset ℚ) : WithTop ℚ := (symmDiff A B).min

lemma rr_comm (A B : Finset ℚ) : rr A B = rr B A := by
  unfold rr; rw [symmDiff_comm]

lemma rr_eq_top_iff (A B : Finset ℚ) : rr A B = ⊤ ↔ A = B := by
  unfold rr
  rw [Finset.min_eq_top, ← Finset.bot_eq_empty, symmDiff_eq_bot]

lemma agree_below {A B : Finset ℚ} {q : ℚ} (hq : (q : WithTop ℚ) < rr A B) :
    (q ∈ A ↔ q ∈ B) := by
  by_contra h
  have hm : q ∈ symmDiff A B := by
    rw [Finset.mem_symmDiff]; tauto
  have := Finset.min_le hm
  exact absurd (lt_of_lt_of_le hq this) (lt_irrefl _)

lemma rr_le_of_mem {A B : Finset ℚ} {q : ℚ} (h : ¬ (q ∈ A ↔ q ∈ B)) :
    rr A B ≤ (q : WithTop ℚ) := by
  have hm : q ∈ symmDiff A B := by
    rw [Finset.mem_symmDiff]; tauto
  exact Finset.min_le hm

lemma rr_ultra (A B E : Finset ℚ) : min (rr A B) (rr B E) ≤ rr A E := by
  unfold rr
  apply Finset.le_min
  intro q hq
  by_contra h
  push Not at h
  have h1 : (q : WithTop ℚ) < rr A B := lt_of_lt_of_le h (min_le_left _ _)
  have h2 : (q : WithTop ℚ) < rr B E := lt_of_lt_of_le h (min_le_right _ _)
  have e1 := agree_below h1
  have e2 := agree_below h2
  rw [Finset.mem_symmDiff] at hq
  tauto

lemma rr_strict {A B E : Finset ℚ} (hAB : A ≠ B) (hBE : B ≠ E) (hAE : A ≠ E) :
    ¬ (rr A B = rr B E ∧ rr B E = rr A E) := by
  rintro ⟨h1, h2⟩
  have hne : rr A B ≠ ⊤ := fun h => hAB ((rr_eq_top_iff A B).1 h)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hne
  have m1 : q ∈ symmDiff A B := Finset.mem_of_min hq.symm
  have m2 : q ∈ symmDiff B E := Finset.mem_of_min (hq.trans h1).symm
  have m3 : q ∈ symmDiff A E := Finset.mem_of_min (hq.trans (h1.trans h2)).symm
  rw [Finset.mem_symmDiff] at m1 m2 m3
  tauto

lemma rr_lt_eq {A B E : Finset ℚ} (h : rr A B < rr B E) : rr A E = rr A B := by
  have u1 := rr_ultra A B E
  have u2 := rr_ultra A E B
  rw [rr_comm E B] at u2
  rw [min_eq_left h.le] at u1
  rcases lt_or_eq_of_le u1 with h3 | h3
  · exfalso
    have : rr A B < min (rr A E) (rr B E) := lt_min h3 h
    exact absurd (lt_of_lt_of_le this u2) (lt_irrefl _)
  · exact h3.symm

lemma rr_ne_min {x y u : Finset ℚ} (h : rr x y ≠ rr y u) : rr x u = min (rr x y) (rr y u) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [min_eq_left h1.le]; exact rr_lt_eq h1
  · rw [min_eq_right h1.le]
    have : rr u y < rr y x := by rw [rr_comm u y, rr_comm y x]; exact h1
    rw [rr_comm x u, rr_lt_eq this, rr_comm u y]

lemma rr_self (A : Finset ℚ) : rr A A = ⊤ := (rr_eq_top_iff A A).2 rfl

lemma filter_helper (A B E : Finset ℚ) (h4 : rr A B < rr B E) :
    (B.filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr B E)).filter
      (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr A B) =
      A.filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < rr A B) := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hB, _⟩, hq⟩
    exact ⟨(agree_below hq).2 hB, hq⟩
  · rintro ⟨hA, hq⟩
    exact ⟨⟨(agree_below hq).1 hA, lt_trans hq h4⟩, hq⟩

lemma fraisse_iff (A B E : Finset ℚ) :
    fraisseRel A B E = true ↔ A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ rr A B < rr B E := by
  simp only [fraisseRel, decide_eq_true_eq]
  simp only [VtxLt, leafJoin]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, _⟩ := h
    exact ⟨h1, h2, h3, h4.1⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hAE : rr A E = rr A B := rr_lt_eq h4
    refine ⟨h1, h2, h3, ⟨h4, ?_⟩, ?_⟩
    · exact filter_helper A B E h4
    · have e : (symmDiff A E).min = (symmDiff A B).min := hAE
      simp only [e]

/-! ## Part 2: `(Z, fraisseRel)` is a binary tree structure -/

lemma tri_order {α : Type} [LinearOrder α] (a b c : α) (u1 : min a b ≤ c) (u2 : min b c ≤ a)
    (u3 : min c a ≤ b) (hs : ¬ (a = b ∧ b = c)) :
    (a < b ∨ a < c ∨ c < a) ∧ ¬ (a < b ∧ a < c) ∧ ¬ (a < b ∧ c < a) ∧ ¬ (a < c ∧ c < a) := by
  simp only [min_le_iff] at u1 u2 u3
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hs
    rcases u1 with h1 | h1 <;> rcases u2 with h2 | h2 <;> rcases u3 with h3 | h3 <;>
      constructor <;> order
  · rintro ⟨h1, h2⟩
    rcases u2 with h3 | h3 <;> order
  · rintro ⟨h1, h2⟩
    rcases u1 with h3 | h3 <;> order
  · rintro ⟨h1, h2⟩; order

theorem tree_Z : IsTreeRel fraisseRel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x : Finset ℚ) (y : Finset ℚ) (z : Finset ℚ) ⟨hxy, hxz, hyz⟩
    rw [fraisse_iff, fraisse_iff]
    constructor
    · rintro ⟨-, -, -, h⟩
      refine ⟨hxz, hxy, fun e => hyz e.symm, ?_⟩
      rw [rr_lt_eq h, rr_comm z y]; exact h
    · rintro ⟨-, -, -, h⟩
      refine ⟨hxy, hxz, hyz, ?_⟩
      rw [rr_lt_eq h, rr_comm y z]; exact h
  · rintro (x : Finset ℚ) (y : Finset ℚ) (z : Finset ℚ) ⟨hxy, hxz, hyz⟩
    simp only [fraisse_iff]
    have u1 := rr_ultra x y z
    have u2 := rr_ultra y z x
    have u3 := rr_ultra z x y
    have hs := rr_strict hxy hyz hxz
    rw [rr_comm z x] at u2 u3
    rw [rr_comm y x] at u2
    rw [rr_comm z y] at u3
    have := tri_order (rr x y) (rr y z) (rr x z) u1 u2 u3 hs
    rw [rr_comm y x, rr_comm z x]
    obtain ⟨t1, t2, t3, t4⟩ := this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases t1 with h | h | h
      · exact Or.inl ⟨hxy, hxz, hyz, h⟩
      · exact Or.inr (Or.inl ⟨fun e => hxy e.symm, hyz, hxz, h⟩)
      · exact Or.inr (Or.inr ⟨fun e => hxz e.symm, fun e => hyz e.symm, hxy, h⟩)
    · rintro ⟨⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩⟩; exact t2 ⟨h1, h2⟩
    · rintro ⟨⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩⟩; exact t3 ⟨h1, h2⟩
    · rintro ⟨⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩⟩; exact t4 ⟨h1, h2⟩
  · rintro (x : Finset ℚ) (y : Finset ℚ) (z : Finset ℚ) (w : Finset ℚ)
      ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ h
    rw [fraisse_iff] at h
    obtain ⟨-, -, -, h⟩ := h
    simp only [fraisse_iff]
    have e1 := rr_lt_eq h
    have u1 := rr_ultra x w y
    have u2 := rr_ultra x y w
    have u3 := rr_ultra w y z
    rcases lt_or_ge (rr w y) (rr y z) with hd | hd
    · exact Or.inr ⟨fun e => hyw e.symm, fun e => hzw e.symm, hyz, hd⟩
    · left
      refine ⟨hxw, hxz, fun e => hzw e.symm, ?_⟩
      rw [rr_comm y w] at u2
      simp only [min_le_iff] at u1 u2 u3
      rcases u1 with h1 | h1 <;> rcases u2 with h2 | h2 <;> rcases u3 with h3 | h3 <;> order
  · rintro (x : Finset ℚ) (y : Finset ℚ) (z : Finset ℚ) h
    rw [Bool.eq_false_iff]
    intro h'
    rw [fraisse_iff] at h'
    rcases h with rfl | rfl | rfl <;> tauto

/-! ## Part 3: generic facts about tree relations -/

section Generic

variable {X : Type} {T : X → X → X → Bool}

lemma T_ne (hT : IsTreeRel T) {a b c : X} (h : T a b c = true) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
  · have := hT.2.2.2 a b c (by tauto)
    rw [this] at h; exact absurd h (by decide)

lemma T_symm (hT : IsTreeRel T) {a b c : X} (h : T a b c = true) : T a c b = true := by
  obtain ⟨h1, h2, h3⟩ := T_ne hT h
  exact (hT.1 a b c ⟨h1, h2, h3⟩).1 h

lemma T_exist (hT : IsTreeRel T) {a b c : X} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    T a b c = true ∨ T b a c = true ∨ T c a b = true :=
  (hT.2.1 a b c ⟨h1, h2, h3⟩).1

lemma T_comp (hT : IsTreeRel T) {a b c d : X} (h : T a b c = true) (had : a ≠ d) (hbd : b ≠ d)
    (hcd : c ≠ d) : T a d c = true ∨ T d b c = true := by
  obtain ⟨h1, h2, h3⟩ := T_ne hT h
  exact hT.2.2.1 a b c d ⟨h1, h2, had, h3, hbd, hcd⟩ h

/-- Two different outgroups of the same triple cannot coexist. -/
lemma excl (hT : IsTreeRel T) {a b c : X} (h : T a b c = true)
    (h' : T b a c = true ∨ T b c a = true ∨ T c a b = true ∨ T c b a = true) : False := by
  obtain ⟨h1, h2, h3⟩ := T_ne hT h
  have U := (hT.2.1 a b c ⟨h1, h2, h3⟩).2
  rcases h' with h' | h' | h' | h'
  · exact U.1 ⟨h, h'⟩
  · exact U.1 ⟨h, T_symm hT h'⟩
  · exact U.2.1 ⟨h, h'⟩
  · exact U.2.1 ⟨h, T_symm hT h'⟩

lemma T_eq_of_imp {T₂ : X → X → X → Bool} (hT : IsTreeRel T) (hT₂ : IsTreeRel T₂)
    (h : ∀ a b c, T a b c = true → T₂ a b c = true) : ∀ a b c, T a b c = T₂ a b c := by
  intro a b c
  cases hb : T a b c
  · by_cases hd : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rcases T_exist hT hd.1 hd.2.1 hd.2.2 with h1 | h1 | h1
      · rw [hb] at h1; exact absurd h1 (by decide)
      · have := h _ _ _ h1
        cases h2 : T₂ a b c
        · rfl
        · exact (excl hT₂ h2 (Or.inl this)).elim
      · have := h _ _ _ h1
        cases h2 : T₂ a b c
        · rfl
        · exact (excl hT₂ h2 (Or.inr (Or.inr (Or.inl this)))).elim
    · symm
      exact hT₂.2.2.2 a b c (by tauto)
  · exact (h _ _ _ hb).symm

lemma trans4 (hT : IsTreeRel T) {w y y' z : X} (h1 : T y y' z = true) (h2 : T w y z = true) :
    T w y' z = true := by
  obtain ⟨a1, a2, a3⟩ := T_ne hT h1
  obtain ⟨b1, b2, b3⟩ := T_ne hT h2
  by_cases hwy' : w = y'
  · subst hwy'; exact (excl hT h1 (Or.inl h2)).elim
  rcases T_comp hT h2 hwy' a1 a3.symm with h | h
  · exact h
  · exact (excl hT h1 (Or.inl h)).elim

/-- D1 -/
lemma d1 (hT : IsTreeRel T) {i w z j : X} (h1 : T i w z = true) (h2 : T z w j = true) :
    T i w j = true := by
  obtain ⟨a1, a2, a3⟩ := T_ne hT h1
  obtain ⟨b1, b2, b3⟩ := T_ne hT h2
  by_cases hij : i = j
  · subst hij; exact (excl hT h1 (Or.inr (Or.inr (Or.inr h2)))).elim
  have h3 : T i j z = true := by
    rcases T_comp hT h1 hij b3 b2 with h | h
    · exact h
    · exact (excl hT h (Or.inr (Or.inr (Or.inr h2)))).elim
  rcases T_comp hT h2 (fun e => a2 e.symm) (fun e => a1 e.symm) (fun e => hij e.symm) with h | h
  · exact (excl hT h (Or.inl (T_symm hT h3))).elim
  · exact h

/-- D2 -/
lemma d2 (hT : IsTreeRel T) {j w z i : X} (h1 : T j w z = true) (h2 : T z w i = true)
    (hij : j ≠ i) : T j z i = true := by
  obtain ⟨a1, a2, a3⟩ := T_ne hT h1
  obtain ⟨b1, b2, b3⟩ := T_ne hT h2
  rcases T_comp hT h1 hij (fun e => b3 e) (fun e => b2 e) with h | h
  · exact T_symm hT h
  · exact (excl hT h (Or.inr (Or.inr (Or.inr h2)))).elim

/-- D3 -/
lemma d3 (hT : IsTreeRel T) {z i j w : X} (h1 : T z i j = true) (h2 : T i w z = true)
    (hwj : w ≠ j) : T w i j = true := by
  obtain ⟨a1, a2, a3⟩ := T_ne hT h1
  obtain ⟨b1, b2, b3⟩ := T_ne hT h2
  have h3 : T j w z = true := by
    rcases T_comp hT h2 a3 hwj a2 with h | h
    · exact (excl hT h1 (Or.inl (T_symm hT h))).elim
    · exact h
  rcases T_comp hT h1 (fun e => b3 e.symm) b1 (fun e => hwj e.symm) with h | h
  · exact (excl hT h (Or.inr (Or.inr (Or.inr h3)))).elim
  · exact h

/-- D4 -/
lemma d4 (hT : IsTreeRel T) {z w i j : X} (h1 : T z w i = true) (h2 : T i z j = true)
    (hwj : w ≠ j) : T w z j = true := by
  obtain ⟨a1, a2, a3⟩ := T_ne hT h1
  obtain ⟨b1, b2, b3⟩ := T_ne hT h2
  have h3 : T j w i = true := by
    rcases T_comp hT h1 b3 hwj b2 with h | h
    · exact (excl hT h2 (Or.inl (T_symm hT h))).elim
    · exact h
  rcases T_comp hT h2 (fun e => a3 e.symm) a1 (fun e => hwj e.symm) with h | h
  · exact (excl hT h (Or.inr (Or.inr (Or.inr h3)))).elim
  · exact h

/-- D5 -/
lemma d5 (hT : IsTreeRel T) {i z j w : X} (h1 : T i z j = true) (h2 : T j w z = true)
    (hiw : i ≠ w) : T i w j = true := by
  obtain ⟨a1, a2, a3⟩ := T_ne hT h1
  obtain ⟨b1, b2, b3⟩ := T_ne hT h2
  rcases T_comp hT h1 hiw (fun e => b3 e.symm) b1 with h | h
  · exact h
  · exact (excl hT h (Or.inr (Or.inr (Or.inr (T_symm hT h2))))).elim

end Generic

/-! ## Part 4: the one-point extension property, and its proof for `Z` -/

/-- Extend `g : Fin n → Y` by a new value `y` at `none`. -/
def oext {Y : Type} {n : ℕ} (g : Fin n → Y) (y : Y) : Option (Fin n) → Y
  | none => y
  | some i => g i

lemma oext_inj {Y : Type} {n : ℕ} (g : Fin n ↪ Y) (y : Y) (hy : ∀ i, g i ≠ y) :
    Function.Injective (oext g y) := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [oext] at h
  · rfl
  · exact absurd h.symm (hy b)
  · exact absurd h (hy a)
  · rw [g.injective h]

/-- The one-point extension property of a relational structure. -/
def EP (Y : Type) (C : Y → Y → Y → Bool) : Prop :=
  ∀ (n : ℕ) (g : Fin n ↪ Y) (P : Pattern (Option (Fin n))),
    (∀ a b c : Fin n, P.1 (some a) (some b) (some c) = C (g a) (g b) (g c)) →
    ∃ y, (∀ i, g i ≠ y) ∧ ∀ a b c, P.1 a b c = C (oext g y a) (oext g y b) (oext g y c)

lemma exists_sep (SB SA : Finset (WithTop ℚ)) (hB : ∀ a ∈ SB, a ≠ ⊤)
    (h : ∀ a ∈ SB, ∀ b ∈ SA, a < b) :
    ∃ t : ℚ, (∀ a ∈ SB, a < (t : WithTop ℚ)) ∧ ∀ b ∈ SA, (t : WithTop ℚ) < b := by
  by_cases hA : SA.Nonempty
  · have hm : ∀ b ∈ SA, SA.min' hA ≤ b := fun b hb => Finset.min'_le _ _ hb
    by_cases hBn : SB.Nonempty
    · have hlt : SB.max' hBn < SA.min' hA := h _ (Finset.max'_mem _ _) _ (Finset.min'_mem _ _)
      obtain ⟨x, hx1, hx2⟩ := exists_between hlt
      obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx2)
      exact ⟨t, fun a ha => lt_of_le_of_lt (Finset.le_max' _ _ ha) hx1,
        fun b hb => lt_of_lt_of_le hx2 (hm b hb)⟩
    · obtain ⟨x, hx⟩ := exists_lt (SA.min' hA)
      obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      refine ⟨t, fun a ha => absurd ⟨a, ha⟩ hBn, fun b hb => lt_of_lt_of_le hx (hm b hb)⟩
  · by_cases hBn : SB.Nonempty
    · obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 (hB _ (Finset.max'_mem SB hBn))
      refine ⟨p + 1, fun a ha => ?_, fun b hb => absurd ⟨b, hb⟩ hA⟩
      have := Finset.le_max' SB a ha
      rw [← hp] at this
      exact lt_of_le_of_lt this (WithTop.coe_lt_coe.2 (by linarith))
    · exact ⟨0, fun a ha => absurd ⟨a, ha⟩ hBn, fun b hb => absurd ⟨b, hb⟩ hA⟩

lemma rr_eq_of {A B : Finset ℚ} {q : ℚ} (h1 : ¬ (q ∈ A ↔ q ∈ B))
    (h2 : ∀ p : ℚ, p < q → (p ∈ A ↔ p ∈ B)) : rr A B = q := by
  apply le_antisymm (rr_le_of_mem h1)
  unfold rr
  apply Finset.le_min
  intro p hp
  by_contra hc
  push Not at hc
  have := h2 p (WithTop.coe_lt_coe.1 hc)
  rw [Finset.mem_symmDiff] at hp
  tauto

lemma exists_deep {n : ℕ} (P : Pattern (Option (Fin n))) (hn : 0 < n) :
    ∃ w : Fin n, ∀ i, P.1 (some w) (some i) none = false := by
  classical
  let c : Fin n → ℕ := fun v => (Finset.univ.filter fun i => P.1 (some v) (some i) none = true).card
  obtain ⟨w, -, hw⟩ := Finset.exists_min_image Finset.univ c ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨w, fun i => ?_⟩
  by_contra hne
  have h : P.1 (some w) (some i) none = true := by simpa using hne
  have hlt : c i < c w := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, by simp [h], ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h'
      exact (T_ne P.2 h').1 rfl
    · intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      exact trans4 P.2 hi' h
  exact absurd (hw i (Finset.mem_univ _)) (not_le.2 hlt)

lemma mem_zpt (W : Finset ℚ) (t q : ℚ) :
    q ∈ (W.filter (fun q => q < t) ∪ (if t ∈ W then ∅ else {t})) ↔
      (q ∈ W ∧ q < t) ∨ (t ∉ W ∧ q = t) := by
  by_cases ht : t ∈ W <;> simp [ht] <;> tauto

lemma rr_zpt (W : Finset ℚ) (t : ℚ) :
    rr (W.filter (fun q => q < t) ∪ (if t ∈ W then ∅ else {t})) W = t := by
  apply rr_eq_of
  · rw [mem_zpt]; by_cases ht : t ∈ W <;> simp [ht]
  · intro p hp
    rw [mem_zpt]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
      · exact h
      · exact absurd hp (lt_irrefl _)
    · intro h; exact Or.inl ⟨h, hp⟩

lemma fr_of (A B E : Finset ℚ) (h1 : A ≠ B) (h2 : A ≠ E) (h3 : B ≠ E) (h : rr A B < rr B E) :
    fraisseRel A B E = true := (fraisse_iff A B E).2 ⟨h1, h2, h3, h⟩

theorem ep_Z : EP Z fraisseRel := by
  classical
  intro n g P hP
  have hT := P.2
  have hPr : ∀ a b c : Fin n, P.1 (some a) (some b) (some c) = true →
      rr (g a) (g b) < rr (g b) (g c) := fun a b c h => by
    rw [hP] at h; exact ((fraisse_iff _ _ _).1 h).2.2.2
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨(∅ : Finset ℚ), fun i => i.elim0, ?_⟩
    have h0 : ∀ o : Option (Fin 0), o = none := fun o => by
      rcases o with _ | o
      · rfl
      · exact o.elim0
    intro a b c
    rw [h0 a, h0 b, h0 c, hT.2.2.2 none none none (Or.inl rfl)]
    exact (tree_Z.2.2.2 _ _ _ (Or.inl rfl)).symm
  obtain ⟨w, hw⟩ := exists_deep P hn
  have gne : ∀ i, i ≠ w → (g i : Finset ℚ) ≠ g w := fun i hi e => hi (g.injective e)
  have cls : ∀ i, i ≠ w → (P.1 none (some w) (some i) = true) ∨
      (P.1 none (some w) (some i) = false ∧ P.1 (some i) (some w) none = true) := by
    intro i hi
    cases hA : P.1 none (some w) (some i)
    · right; refine ⟨rfl, ?_⟩
      rcases T_exist hT (a := none) (b := some w) (c := some i) (by simp) (by simp)
        (by simpa using fun e => hi e.symm) with h | h | h
      · rw [hA] at h; exact absurd h (by decide)
      · have := hw i; rw [T_symm hT h] at this; exact absurd this (by decide)
      · exact T_symm hT h
    · left; rfl
  let SA := (Finset.univ.filter (fun i => i ≠ w ∧ P.1 none (some w) (some i) = true)).image
    (fun i => rr (g w) (g i))
  let SB := (Finset.univ.filter (fun i => i ≠ w ∧ P.1 none (some w) (some i) = false)).image
    (fun i => rr (g w) (g i))
  have hBtop : ∀ a ∈ SB, a ≠ ⊤ := by
    intro a ha
    simp only [SB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := ha
    intro e; exact gne i hi ((rr_eq_top_iff _ _).1 e).symm
  have hsep : ∀ a ∈ SB, ∀ b ∈ SA, a < b := by
    intro a ha b hb
    simp only [SB, SA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨i, ⟨hi, hBi⟩, rfl⟩ := ha
    obtain ⟨j, ⟨hj, hAj⟩, rfl⟩ := hb
    have hBi' : P.1 (some i) (some w) none = true := by
      rcases cls i hi with h | h
      · rw [hBi] at h; exact absurd h (by decide)
      · exact h.2
    have := hPr i w j (d1 hT hBi' hAj)
    rw [rr_comm (g i) (g w)] at this
    exact this
  obtain ⟨t, ht1, ht2⟩ := exists_sep SB SA hBtop hsep
  obtain ⟨z, hzdef⟩ : ∃ z : Finset ℚ,
      z = (show Finset ℚ from g w).filter (fun q => q < t) ∪
        (if t ∈ (show Finset ℚ from g w) then ∅ else {t}) := ⟨_, rfl⟩
  have hzW : rr z (g w) = t := by rw [hzdef]; exact rr_zpt (show Finset ℚ from g w) t
  have st : ∀ i, i ≠ w →
      (P.1 none (some w) (some i) = true ∧ (t : WithTop ℚ) < rr (g w) (g i) ∧ rr z (g i) = t) ∨
      (P.1 none (some w) (some i) = false ∧ P.1 (some i) (some w) none = true ∧
        rr (g w) (g i) < t ∧ rr z (g i) = rr (g w) (g i)) := by
    intro i hi
    rcases cls i hi with h | h
    · have h1 : (t : WithTop ℚ) < rr (g w) (g i) := ht2 _ (by
        simp only [SA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, ⟨hi, h⟩, rfl⟩)
      refine Or.inl ⟨h, h1, ?_⟩
      have hne : rr z (g w) ≠ rr (g w) (g i) := by rw [hzW]; exact ne_of_lt h1
      rw [rr_ne_min hne, hzW, min_eq_left h1.le]
    · have h1 : rr (g w) (g i) < (t : WithTop ℚ) := ht1 _ (by
        simp only [SB, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, ⟨hi, h.1⟩, rfl⟩)
      refine Or.inr ⟨h.1, h.2, h1, ?_⟩
      have hne : rr z (g w) ≠ rr (g w) (g i) := by rw [hzW]; exact ne_of_gt h1
      rw [rr_ne_min hne, hzW, min_eq_right h1.le]
  have hz_ne : ∀ i, g i ≠ z := by
    intro i e
    by_cases hi : i = w
    · have : rr z (g w) = ⊤ := (rr_eq_top_iff _ _).2 (by rw [← hi]; exact e.symm)
      rw [hzW] at this; exact WithTop.coe_ne_top this
    · have : rr z (g i) = ⊤ := (rr_eq_top_iff _ _).2 e.symm
      rcases st i hi with h | h
      · rw [h.2.2] at this; exact WithTop.coe_ne_top this
      · rw [h.2.2.2] at this; exact (ne_top_of_lt h.2.2.1) this
  have C1 : ∀ j k, P.1 none (some j) (some k) = true → rr z (g j) < rr (g j) (g k) := by
    intro j k h
    obtain ⟨-, -, hjk⟩ := T_ne hT h
    have hjk' : j ≠ k := fun e => hjk (by rw [e])
    by_cases hj : j = w
    · rw [hj] at h hjk' ⊢
      rcases st k (fun e => hjk' e.symm) with s | s
      · rw [hzW, rr_comm (g w) (g k)]
        rw [rr_comm (g w) (g k)] at s
        exact s.2.1
      · rw [s.1] at h; exact absurd h (by decide)
    by_cases hk : k = w
    · rw [hk] at h ⊢
      rcases st j hj with s | s
      · rw [s.2.2, rr_comm (g j) (g w)]; exact s.2.1
      · rw [T_symm hT h] at s; exact absurd s.1 (by decide)
    rcases st j hj with sj | sj
    · rw [sj.2.2]
      rcases st k hk with sk | sk
      · have u := rr_ultra (g j) (g w) (g k)
        rw [rr_comm (g j) (g w)] at u
        exact lt_of_lt_of_le (lt_min sj.2.1 sk.2.1) u
      · exact (excl hT h (Or.inr (Or.inr (Or.inl
          (d2 hT sk.2.1 sj.1 (fun e => hjk' (Option.some_injective _ e).symm)))))).elim
    · rw [sj.2.2.2]
      exact hPr w j k (d3 hT h sj.2.1 (fun e => hk (Option.some_injective _ e).symm))
  have C2 : ∀ i k, P.1 (some i) none (some k) = true → rr (g i) z < rr z (g k) := by
    intro i k h
    obtain ⟨-, -, hik⟩ := T_ne hT h
    by_cases hi : i = w
    · rw [hi] at h
      have := hw k; rw [T_symm hT h] at this; exact absurd this (by decide)
    rcases st i hi with si | si
    · by_cases hk : k = w
      · rw [hk] at h; exact (excl hT (T_symm hT h) (Or.inr (Or.inr (Or.inr si.1)))).elim
      · have h2 := hw k
        rw [T_symm hT (d4 hT si.1 h (fun e => hk (Option.some_injective _ e).symm))] at h2
        exact absurd h2 (by decide)
    · rw [rr_comm (g i) z, si.2.2.2]
      by_cases hk : k = w
      · rw [hk, hzW]; exact si.2.2.1
      rcases st k hk with sk | sk
      · rw [sk.2.2]; exact si.2.2.1
      · rw [sk.2.2.2]
        have := hPr i w k (d5 hT h sk.2.1 (fun e => hi (Option.some_injective _ e)))
        rw [rr_comm (g i) (g w)] at this
        exact this
  refine ⟨z, hz_ne, ?_⟩
  have hinj := oext_inj g z hz_ne
  apply T_eq_of_imp hT (tree_Z.comap ⟨oext g z, hinj⟩)
  intro a b c habc
  show fraisseRel (oext g z a) (oext g z b) (oext g z c) = true
  obtain ⟨d1', d2', d3'⟩ := T_ne hT habc
  have n1 : oext g z a ≠ oext g z b := fun e => d1' (hinj e)
  have n2 : oext g z a ≠ oext g z c := fun e => d2' (hinj e)
  have n3 : oext g z b ≠ oext g z c := fun e => d3' (hinj e)
  rcases a with _ | i <;> rcases b with _ | j <;> rcases c with _ | k
  · exact (d1' rfl).elim
  · exact (d1' rfl).elim
  · exact (d2' rfl).elim
  · exact fr_of _ _ _ n1 n2 n3 (C1 j k habc)
  · exact (d3' rfl).elim
  · exact fr_of _ _ _ n1 n2 n3 (C2 i k habc)
  · have h' := C2 i j (T_symm hT habc)
    have := fr_of (g i) z (g j) n2 n1 (Ne.symm n3) h'
    exact T_symm tree_Z this
  · show fraisseRel (g i) (g j) (g k) = true
    rw [← hP]; exact habc

/-! ## Part 5: back-and-forth -/

section BF

variable {X Y : Type} (CX : X → X → X → Bool) (CY : Y → Y → Y → Bool)

/-- A finite partial isomorphism, given by its graph. -/
def Good (p : Finset (X × Y)) : Prop :=
  (∀ q ∈ p, ∀ q' ∈ p, (q.1 = q'.1 ↔ q.2 = q'.2)) ∧
  ∀ q₁ ∈ p, ∀ q₂ ∈ p, ∀ q₃ ∈ p, CX q₁.1 q₂.1 q₃.1 = CY q₁.2 q₂.2 q₃.2

variable {CX CY}

lemma good_empty : Good CX CY (∅ : Finset (X × Y)) := by
  constructor <;> simp

lemma good_swap [DecidableEq X] [DecidableEq Y] {p : Finset (X × Y)} (h : Good CX CY p) :
    Good CY CX (p.image Prod.swap) := by
  constructor
  · intro q hq q' hq'
    simp only [Finset.mem_image] at hq hq'
    obtain ⟨r, hr, rfl⟩ := hq
    obtain ⟨r', hr', rfl⟩ := hq'
    exact (h.1 r hr r' hr').symm
  · intro q₁ h₁ q₂ h₂ q₃ h₃
    simp only [Finset.mem_image] at h₁ h₂ h₃
    obtain ⟨r₁, hr₁, rfl⟩ := h₁
    obtain ⟨r₂, hr₂, rfl⟩ := h₂
    obtain ⟨r₃, hr₃, rfl⟩ := h₃
    exact (h.2 r₁ hr₁ r₂ hr₂ r₃ hr₃).symm

lemma fwd [DecidableEq X] [DecidableEq Y] (hX : IsTreeRel CX) (hY : EP Y CY)
    {p : Finset (X × Y)} (hp : Good CX CY p) (x : X) : ∃ y, Good CX CY (insert (x, y) p) := by
  by_cases hx : ∃ y, (x, y) ∈ p
  · obtain ⟨y, hy⟩ := hx
    exact ⟨y, by rwa [Finset.insert_eq_of_mem hy]⟩
  push Not at hx
  let e : Fin p.card ≃ p := p.equivFin.symm
  have hinjY : Function.Injective (fun i => (e i).1.2) := by
    intro i j hij
    have h1 := (hp.1 _ (e i).2 _ (e j).2).2 hij
    exact e.injective (Subtype.ext (Prod.ext h1 hij))
  let gY : Fin p.card ↪ Y := ⟨fun i => (e i).1.2, hinjY⟩
  let hXf : Option (Fin p.card) → X := oext (fun i => (e i).1.1) x
  have hinjX : Function.Injective hXf := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [hXf, oext] at hab
    · rfl
    · exact absurd (show ((e b).1.1, (e b).1.2) ∈ p from (e b).2) (by rw [← hab]; exact hx _)
    · exact absurd (show ((e a).1.1, (e a).1.2) ∈ p from (e a).2) (by rw [hab]; exact hx _)
    · have h1 := (hp.1 _ (e a).2 _ (e b).2).1 hab
      rw [e.injective (Subtype.ext (Prod.ext hab h1))]
  let P : Pattern (Option (Fin p.card)) :=
    ⟨fun a b c => CX (hXf a) (hXf b) (hXf c), hX.comap ⟨hXf, hinjX⟩⟩
  obtain ⟨y, hy1, hy2⟩ := hY p.card gY P (fun a b c => hp.2 _ (e a).2 _ (e b).2 _ (e c).2)
  have hinjY' := oext_inj gY y hy1
  have rep : ∀ q ∈ insert (x, y) p, ∃ o, q = (hXf o, oext gY y o) := by
    intro q hq
    rw [Finset.mem_insert] at hq
    rcases hq with rfl | hq
    · exact ⟨none, rfl⟩
    · refine ⟨some (e.symm ⟨q, hq⟩), ?_⟩
      show q = ((e (e.symm ⟨q, hq⟩)).1.1, (e (e.symm ⟨q, hq⟩)).1.2)
      rw [Equiv.apply_symm_apply]
  refine ⟨y, ?_, ?_⟩
  · intro q hq q' hq'
    obtain ⟨o, rfl⟩ := rep q hq
    obtain ⟨o', rfl⟩ := rep q' hq'
    exact ⟨fun h => by rw [hinjX h], fun h => by rw [hinjY' h]⟩
  · intro q₁ h₁ q₂ h₂ q₃ h₃
    obtain ⟨o₁, rfl⟩ := rep q₁ h₁
    obtain ⟨o₂, rfl⟩ := rep q₂ h₂
    obtain ⟨o₃, rfl⟩ := rep q₃ h₃
    exact hy2 o₁ o₂ o₃

lemma bwd [DecidableEq X] [DecidableEq Y] (hY : IsTreeRel CY) (hX : EP X CX)
    {p : Finset (X × Y)} (hp : Good CX CY p) (y : Y) : ∃ x, Good CX CY (insert (x, y) p) := by
  obtain ⟨x, hx⟩ := fwd hY hX (good_swap hp) y
  refine ⟨x, ?_⟩
  have := good_swap hx
  rwa [Finset.image_insert, Finset.image_image, Prod.swap_swap_eq, Finset.image_id] at this

variable (CX CY)

/-- One back-and-forth step. -/
noncomputable def bfStep [DecidableEq X] [DecidableEq Y] (hX : IsTreeRel CX) (hY : IsTreeRel CY)
    (eX : EP X CX) (eY : EP Y CY) (sX : ℕ → X) (sY : ℕ → Y)
    (s : {p : Finset (X × Y) // Good CX CY p}) (k : ℕ) : {p : Finset (X × Y) // Good CX CY p} :=
  let h1 := fwd hX eY s.2 (sX k)
  let p1 : {p : Finset (X × Y) // Good CX CY p} := ⟨insert (sX k, h1.choose) s.1, h1.choose_spec⟩
  let h2 := bwd hY eX p1.2 (sY k)
  ⟨insert (h2.choose, sY k) p1.1, h2.choose_spec⟩

noncomputable def bfSeq [DecidableEq X] [DecidableEq Y] (hX : IsTreeRel CX) (hY : IsTreeRel CY)
    (eX : EP X CX) (eY : EP Y CY) (sX : ℕ → X) (sY : ℕ → Y)
    (s0 : {p : Finset (X × Y) // Good CX CY p}) : ℕ → {p : Finset (X × Y) // Good CX CY p}
  | 0 => s0
  | k + 1 => bfStep CX CY hX hY eX eY sX sY (bfSeq hX hY eX eY sX sY s0 k) k

variable {CX CY}

theorem back_and_forth [Countable X] [Countable Y] [Nonempty X] [Nonempty Y]
    (hX : IsTreeRel CX) (hY : IsTreeRel CY) (eX : EP X CX) (eY : EP Y CY)
    {p0 : Finset (X × Y)} (h0 : Good CX CY p0) :
    ∃ φ : X ≃ Y, (∀ a b c, CY (φ a) (φ b) (φ c) = CX a b c) ∧ ∀ q ∈ p0, φ q.1 = q.2 := by
  classical
  obtain ⟨sX, hsX⟩ := exists_surjective_nat X
  obtain ⟨sY, hsY⟩ := exists_surjective_nat Y
  let S := bfSeq CX CY hX hY eX eY sX sY ⟨p0, h0⟩
  have Ssucc : ∀ k, (S k).1 ⊆ (S (k + 1)).1 := by
    intro k
    show (S k).1 ⊆ (bfStep CX CY hX hY eX eY sX sY (S k) k).1
    simp only [bfStep]
    exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have Smono : Monotone (fun k => (S k).1) := monotone_nat_of_le_succ Ssucc
  have hXin : ∀ k, ∃ y, (sX k, y) ∈ (S (k + 1)).1 := by
    intro k
    show ∃ y, (sX k, y) ∈ (bfStep CX CY hX hY eX eY sX sY (S k) k).1
    simp only [bfStep]
    exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hYin : ∀ k, ∃ x, (x, sY k) ∈ (S (k + 1)).1 := by
    intro k
    show ∃ x, (x, sY k) ∈ (bfStep CX CY hX hY eX eY sX sY (S k) k).1
    simp only [bfStep]
    exact ⟨_, Finset.mem_insert_self _ _⟩
  let U : X → Y → Prop := fun x y => ∃ k, (x, y) ∈ (S k).1
  have tot : ∀ x, ∃ y, U x y := by
    intro x
    obtain ⟨k, rfl⟩ := hsX x
    obtain ⟨y, hy⟩ := hXin k
    exact ⟨y, k + 1, hy⟩
  let f : X → Y := fun x => (tot x).choose
  have hf : ∀ x, U x (f x) := fun x => (tot x).choose_spec
  -- any two members lie in a common stage
  have common : ∀ {q q'}, (∃ k, q ∈ (S k).1) → (∃ k, q' ∈ (S k).1) →
      ∃ m, q ∈ (S m).1 ∧ q' ∈ (S m).1 := by
    rintro q q' ⟨k, hk⟩ ⟨k', hk'⟩
    exact ⟨max k k', Smono (le_max_left _ _) hk, Smono (le_max_right _ _) hk'⟩
  have funct : ∀ x y, U x y → f x = y := by
    intro x y h
    obtain ⟨m, h1, h2⟩ := common (hf x) h
    exact ((S m).2.1 _ h1 _ h2).1 rfl
  have finj : Function.Injective f := by
    intro x x' h
    obtain ⟨m, h1, h2⟩ := common (hf x) (hf x')
    exact ((S m).2.1 _ h1 _ h2).2 h
  have fsurj : Function.Surjective f := by
    intro y
    obtain ⟨k, rfl⟩ := hsY y
    obtain ⟨x, hx⟩ := hYin k
    exact ⟨x, funct x _ ⟨k + 1, hx⟩⟩
  refine ⟨Equiv.ofBijective f ⟨finj, fsurj⟩, ?_, ?_⟩
  · intro a b c
    show CY (f a) (f b) (f c) = CX a b c
    obtain ⟨k1, h1⟩ := hf a
    obtain ⟨k2, h2⟩ := hf b
    obtain ⟨k3, h3⟩ := hf c
    have e1 : (a, f a) ∈ (S (max k1 (max k2 k3))).1 := Smono (le_max_left _ _) h1
    have e2 : (b, f b) ∈ (S (max k1 (max k2 k3))).1 :=
      Smono ((le_max_left k2 k3).trans (le_max_right _ _)) h2
    have e3 : (c, f c) ∈ (S (max k1 (max k2 k3))).1 :=
      Smono ((le_max_right k2 k3).trans (le_max_right _ _)) h3
    exact ((S _).2.2 _ e1 _ e2 _ e3).symm
  · intro q hq
    exact funct q.1 q.2 ⟨0, hq⟩

end BF

/-! ## Part 6: universality, homogeneity, and the main theorem -/

theorem univ_of_EP {Y : Type} {CY : Y → Y → Y → Bool} (hY : EP Y CY) (n : ℕ)
    (P : Pattern (Fin n)) : ∃ f : Fin n ↪ Y, ∀ a b c, CY (f a) (f b) (f c) = P.1 a b c := by
  classical
  have key : ∀ k, ∃ p : Finset (Fin n × Y), Good P.1 CY p ∧
      ∀ i : Fin n, i.val < k → ∃ y, (i, y) ∈ p := by
    intro k
    induction k with
    | zero => exact ⟨∅, good_empty, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨p, hp, hcov⟩ := ih
      by_cases hk : k < n
      · obtain ⟨y, hy⟩ := fwd P.2 hY hp ⟨k, hk⟩
        refine ⟨_, hy, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · obtain ⟨y', hy'⟩ := hcov i hi
          exact ⟨y', Finset.mem_insert_of_mem hy'⟩
        · refine ⟨y, ?_⟩
          have : i = ⟨k, hk⟩ := Fin.ext hi
          rw [this]; exact Finset.mem_insert_self _ _
      · exact ⟨p, hp, fun i _ => hcov i (lt_of_lt_of_le i.2 (not_lt.1 hk))⟩
  obtain ⟨p, hp, hcov⟩ := key n
  let f : Fin n → Y := fun i => (hcov i i.2).choose
  have hf : ∀ i, (i, f i) ∈ p := fun i => (hcov i i.2).choose_spec
  refine ⟨⟨f, fun i j h => (hp.1 _ (hf i) _ (hf j)).2 h⟩, fun a b c => ?_⟩
  exact (hp.2 _ (hf a) _ (hf b) _ (hf c)).symm

theorem homog_of_EP {X : Type} [Countable X] [Nonempty X] {C : X → X → X → Bool}
    (hT : IsTreeRel C) (hE : EP X C) (Y₁ Y₂ : Finset X) (f : ↥Y₁ ≃ ↥Y₂)
    (hf : ∀ a b c : ↥Y₁, C ↑(f a) ↑(f b) ↑(f c) = C ↑a ↑b ↑c) :
    ∃ g : X ≃ X, (∀ a b c, C (g a) (g b) (g c) = C a b c) ∧ ∀ y : ↥Y₁, g ↑y = ↑(f y) := by
  classical
  let p0 : Finset (X × X) := Y₁.attach.image (fun a => (a.1, (f a).1))
  have h0 : Good C C p0 := by
    constructor
    · intro q hq q' hq'
      simp only [p0, Finset.mem_image, Finset.mem_attach, true_and] at hq hq'
      obtain ⟨a, rfl⟩ := hq
      obtain ⟨a', rfl⟩ := hq'
      constructor
      · intro h
        have : a = a' := Subtype.ext h
        rw [this]
      · intro h
        have : f a = f a' := Subtype.ext h
        rw [f.injective this]
    · intro q₁ h₁ q₂ h₂ q₃ h₃
      simp only [p0, Finset.mem_image, Finset.mem_attach, true_and] at h₁ h₂ h₃
      obtain ⟨a, rfl⟩ := h₁
      obtain ⟨b, rfl⟩ := h₂
      obtain ⟨c, rfl⟩ := h₃
      exact (hf a b c).symm
  obtain ⟨φ, hφ1, hφ2⟩ := back_and_forth hT hT hE hE h0
  refine ⟨φ, hφ1, fun y => ?_⟩
  exact hφ2 (y.1, (f y).1) (by
    simp only [p0, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨y, rfl⟩)

/-- Homogeneity, restated for two embeddings of `Fin m`. -/
theorem homog_emb {X : Type} {C : X → X → X → Bool}
    (hH : ∀ (Y₁ Y₂ : Finset X) (f : ↥Y₁ ≃ ↥Y₂),
      (∀ a b c : ↥Y₁, C ↑(f a) ↑(f b) ↑(f c) = C ↑a ↑b ↑c) →
      ∃ g : X ≃ X, (∀ a b c, C (g a) (g b) (g c) = C a b c) ∧ ∀ y : ↥Y₁, g ↑y = ↑(f y))
    {m : ℕ} (u v : Fin m ↪ X) (huv : ∀ a b c, C (v a) (v b) (v c) = C (u a) (u b) (u c)) :
    ∃ g : X ≃ X, (∀ a b c, C (g a) (g b) (g c) = C a b c) ∧ ∀ i, g (u i) = v i := by
  classical
  let eu : Fin m ≃ ↥(Finset.univ.map u) := Equiv.ofBijective
    (fun i => ⟨u i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h => u.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨x, hx⟩ := x
      rw [Finset.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨i, rfl⟩⟩
  let ev : Fin m ≃ ↥(Finset.univ.map v) := Equiv.ofBijective
    (fun i => ⟨v i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h => v.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨x, hx⟩ := x
      rw [Finset.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact ⟨i, rfl⟩⟩
  have keyf : ∀ i, (eu.symm.trans ev) (eu i) = ev i := fun i => by simp
  obtain ⟨g, hg1, hg2⟩ := hH _ _ (eu.symm.trans ev) (by
    intro a b c
    obtain ⟨i, rfl⟩ := eu.surjective a
    obtain ⟨j, rfl⟩ := eu.surjective b
    obtain ⟨k, rfl⟩ := eu.surjective c
    rw [keyf, keyf, keyf]
    exact huv i j k)
  refine ⟨g, hg1, fun i => ?_⟩
  have := hg2 (eu i)
  rw [keyf] at this
  exact this

theorem EP_of_limit {X : Type} {C : X → X → X → Bool} (hL : IsFraisseLimit X C) : EP X C := by
  classical
  obtain ⟨-, -, hT, hU, hH⟩ := hL
  intro n g P hP
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv n
  obtain ⟨F, hF⟩ := hU (n + 1) (P.relabel e.symm)
  let F' : Option (Fin n) → X := fun o => F (e.symm o)
  have hF'inj : Function.Injective F' := fun a b h => e.symm.injective (F.injective h)
  have hF' : ∀ a b c, C (F' a) (F' b) (F' c) = P.1 a b c := by
    intro a b c
    have := hF (e.symm a) (e.symm b) (e.symm c)
    simp only [Pattern.relabel, Pattern.comap, Equiv.symm_symm, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply] at this
    exact this
  let u : Fin n ↪ X := ⟨fun i => F' (some i), fun i j h => Option.some_injective _ (hF'inj h)⟩
  obtain ⟨gr, hgr1, hgr2⟩ := homog_emb hH u g (fun a b c => by
    show C (g a) (g b) (g c) = C (F' (some a)) (F' (some b)) (F' (some c))
    rw [hF', hP])
  have key : ∀ o, oext g (gr (F' none)) o = gr (F' o) := by
    intro o
    rcases o with _ | i
    · rfl
    · exact (hgr2 i).symm
  refine ⟨gr (F' none), fun i h => ?_, fun a b c => ?_⟩
  · rw [← hgr2 i] at h
    exact absurd (hF'inj (gr.injective h)) (by simp)
  · rw [key, key, key, hgr1, hF']

end PhyloCSP.F74Aux

open PhyloCSP PhyloCSP.F74Aux in
theorem solution :
    IsFraisseLimit Z fraisseRel ∧
      ∀ (X : Type) (C : X → X → X → Bool), IsFraisseLimit X C →
        ∃ e : X ≃ Z, ∀ a b c, C a b c = fraisseRel (e a) (e b) (e c) := by
  refine ⟨⟨inferInstance, inferInstance, tree_Z, univ_of_EP ep_Z, homog_of_EP tree_Z ep_Z⟩, ?_⟩
  intro X C hL
  have hE := EP_of_limit hL
  obtain ⟨hc, hne, hT, -, -⟩ := hL
  have := hc
  have := hne
  obtain ⟨φ, hφ, -⟩ := back_and_forth hT tree_Z hE ep_Z (good_empty (CX := C) (CY := fraisseRel))
  exact ⟨φ, fun a b c => (hφ a b c).symm⟩
