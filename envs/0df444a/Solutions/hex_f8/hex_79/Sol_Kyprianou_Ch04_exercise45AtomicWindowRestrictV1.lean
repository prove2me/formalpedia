-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45AtomicWindowRestrictV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:24:59.887621+00:00
-- url     : https://prove2.me/submissions/1ec42888-3804-43d0-961a-9335fafa89b2

import Mathlib
open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- Restricting a finite unit-atom measure filters its finite atom set. -/
theorem solution (μ : Measure (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hF : μ = ∑ p ∈ F, Measure.dirac p)
    (R : Set (ℝ × ℝ)) (hR : MeasurableSet R) :
    μ.restrict R = ∑ p ∈ F.filter (fun p => p ∈ R), Measure.dirac p := by
  ext D hD
  rw [Measure.restrict_apply hD, hF, Measure.finsetSum_apply,
    Measure.finsetSum_apply, Finset.sum_filter]
  simp only [Measure.dirac_apply' _ (hD.inter hR), Measure.dirac_apply' _ hD]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hr : p ∈ R <;> simp [Set.indicator_apply, hr]
