-- Prove2me | solution 1 for Kyprianou.Ch05.densityIntervalMassDifference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:34:39.096893+00:00
-- url     : https://prove2.me/submissions/7a958ef5-6a37-4f02-bb53-62f644485875

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Split the cumulative interval into disjoint consecutive intervals. -/
theorem solution (U : Measure Real) (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b)
    (hfin : U (Icc 0 b) < ⊤) :
    (U (Icc 0 b)).toReal - (U (Icc 0 a)).toReal = (U (Ioc a b)).toReal := by
  have he : Icc (0 : Real) a ∪ Ioc a b = Icc 0 b := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioc]
    constructor
    · rintro (h|h) <;> constructor <;> linarith
    · intro h
      by_cases hx : x ≤ a
      · exact Or.inl ⟨h.1,hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx,h.2⟩
  have hd : Disjoint (Icc (0 : Real) a) (Ioc a b) :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1)
  have h₁ : U (Icc 0 a) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Icc_subset_Icc_right hab)) hfin).ne
  have hsub : Ioc a b ⊆ Icc 0 b := fun _ h => ⟨ha.trans h.1.le,h.2⟩
  have h₂ : U (Ioc a b) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) hfin).ne
  have hu := measureReal_union (μ := U) hd measurableSet_Ioc h₁ h₂
  rw [he] at hu
  exact sub_eq_iff_eq_add.mpr (hu.trans (add_comm _ _))
