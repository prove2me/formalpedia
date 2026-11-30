-- Prove2me | solution 1 for Kyprianou.Ch05.aeProbabilityZeroOfAeSpatialZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:34:37.257827+00:00
-- url     : https://prove2.me/submissions/4f3924c1-b01c-44e9-919f-aa4a0420d2a3

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Reverse null sections by Tonelli. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set (Ω × ℝ))
    (hA : MeasurableSet A)
    (hsec : ∀ᵐ ω ∂P, volume (Prod.mk ω ⁻¹' A) = 0)
    (hm : Measurable fun z : ℝ =>
      P ((fun ω => (ω, z)) ⁻¹' A)) :
    ∀ᵐ z ∂(volume : Measure ℝ),
      P ((fun ω => (ω, z)) ⁻¹' A) = 0 := by
  have hprod : (P.prod volume) A = 0 := by
    rw [Measure.prod_apply hA]
    calc
      (∫⁻ ω, volume (Prod.mk ω ⁻¹' A) ∂P) =
          ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P := lintegral_congr_ae hsec
      _ = 0 := by simp
  rw [Measure.prod_apply_symm hA] at hprod
  exact (lintegral_eq_zero_iff hm).mp hprod

