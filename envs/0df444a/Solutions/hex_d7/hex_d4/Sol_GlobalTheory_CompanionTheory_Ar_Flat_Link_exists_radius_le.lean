-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Link.exists_radius_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:05:13.73615+00:00
-- url     : https://prove2.me/submissions/b955584e-5ce2-4cf9-91f4-272cdffbd0cf

import Mathlib

theorem solution {I : Type} (s : Finset I) (c : ℝ) (hc : 0 < c) (f : I → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ c ∧ ∀ i ∈ s, ρ ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c, hc, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ, h0, hc', h⟩ := ih
    refine ⟨min ρ (f a), lt_min h0 (hf a), (min_le_left _ _).trans hc', ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)
