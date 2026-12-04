-- Prove2me | Theorems.hex_1f.hex_2a.Thm_exponentialClockFubiniForAEMeasurableRewardV1
-- name    : exponentialClockFubiniForAEMeasurableRewardV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:55:30.323582+00:00
-- url     : https://prove2.me/theorems/1f2a93fb-a2d0-5355-b03f-e2f4d571407b
-- title:
--   Exponential-clock Fubini for almost-surely measurable payoffs
-- statement:
--   The standard exponential-clock Fubini identity also holds for nonnegative rewards measurable almost surely. A measurable version of the reward agrees for almost every chronological time at almost every original sample point.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, normalized occupation bridge

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem exponentialClockFubiniForAEMeasurableRewardV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Q : Measure (Omega × NNReal)) (q : ℝ) (hq : 0 < q)
    (hFub : ∀ K : Omega × NNReal → ENNReal, Measurable K →
      (∫⁻ z, K z ∂Q) = ENNReal.ofReal q *
        (∫⁻ w : Omega, ∫⁻ t : ℝ in Ioi 0,
          ENNReal.ofReal (Real.exp (-q*t)) * K (w,t.toNNReal) ∂volume ∂P))
    (f : Omega × NNReal → ENNReal) (hf : AEMeasurable f Q) :
    (∫⁻ z, f z ∂Q) = ENNReal.ofReal q *
      (∫⁻ w : Omega, ∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal (Real.exp (-q*t)) * f (w,t.toNNReal) ∂volume ∂P) ∧
    ∃ g : Omega × NNReal → ENNReal, Measurable g ∧
      ∀ᵐ w ∂P, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 0)),
        f (w,t.toNNReal) = g (w,t.toNNReal) := by sorry
