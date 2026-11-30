-- Prove2me | Theorems.hex_27.hex_37.Thm_Kyprianou_Ch05_stoppedStateFutureDiscountedIntegralV1
-- name    : Kyprianou.Ch05.stoppedStateFutureDiscountedIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:44:20.334265+00:00
-- url     : https://prove2.me/theorems/2737f1e6-f5ff-5e83-95d4-ce10d6fa8d11
-- title:
--   Discounted future integral from a stopped-state product law
-- statement:
--   Integrate the discount and future payoff against the stopped-state/future joint law. Tonelli and the constant-factor identity give the expected future payoff conditional on the state.
-- source:
--   Kyprianou (2006), Theorem 3.1; strong Markov discounted hitting argument

import Mathlib
open MeasureTheory Set Function
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.stoppedStateFutureDiscountedIntegralV1
    {Ω E F : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure F) [IsProbabilityMeasure ν]
    (H : Ω → E) (Y : Ω → F)
    (hH : AEMeasurable H μ) (hY : AEMeasurable Y μ)
    (hLaw : Measure.map (fun ω => (H ω, Y ω)) μ = (Measure.map H μ).prod ν)
    (D : E → ℝ≥0∞) (hD : Measurable D)
    (g : E × F → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, D (H ω) * g (H ω, Y ω) ∂μ) =
      ∫⁻ ω, D (H ω) * (∫⁻ y, g (H ω, y) ∂ν) ∂μ := by sorry
