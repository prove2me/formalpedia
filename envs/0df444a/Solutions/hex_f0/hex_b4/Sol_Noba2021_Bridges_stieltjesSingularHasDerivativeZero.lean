-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesSingularHasDerivativeZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:11:42.931822+00:00
-- url     : https://prove2.me/submissions/2a2e10a1-d01e-4de2-9d56-b7c99e5e19d6

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (A : StieltjesFunction ℝ) (h : A.measure ⟂ₘ (volume : Measure ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt A 0 t := by
  filter_upwards [A.ae_hasDerivAt,h.rnDeriv_ae_eq_zero] with t ht ht0
  rw [Pi.zero_apply] at ht0
  simpa only [ht0,ENNReal.toReal_zero] using ht
