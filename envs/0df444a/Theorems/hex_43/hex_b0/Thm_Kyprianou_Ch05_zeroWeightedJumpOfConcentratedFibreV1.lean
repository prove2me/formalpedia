-- Prove2me | Theorems.hex_43.hex_b0.Thm_Kyprianou_Ch05_zeroWeightedJumpOfConcentratedFibreV1
-- name    : Kyprianou.Ch05.zeroWeightedJumpOfConcentratedFibreV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:29:18.820701+00:00
-- url     : https://prove2.me/theorems/43b0a7a7-338f-49d6-9b7c-f0d65c2eba77
-- title:
--   zeroWeightedJumpOfConcentratedFibreV1
-- statement:
--   Vanishing positive-weight fibre implies a zero coordinate jump.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.zeroWeightedJumpOfConcentratedFibreV1
    {E : Type} [MeasurableSpace E] (μ : Measure (ℝ × E)) (q : E → ℝ)
    (t : ℝ) (e : E) (hzero : q e = 0)
    (hsupport : μ ({t} ×ˢ {y : E | 0 < q y}) = 0)
    (f : NNReal → ℝ) (ht : 0 < t)
    (hjump : f t.toNNReal - Function.leftLim f t.toNNReal =
      (∫⁻ z in {t} ×ˢ {y : E | 0 < q y}, ENNReal.ofReal (q z.2) ∂μ).toReal) :
    f t.toNNReal = Function.leftLim f t.toNNReal := by sorry
