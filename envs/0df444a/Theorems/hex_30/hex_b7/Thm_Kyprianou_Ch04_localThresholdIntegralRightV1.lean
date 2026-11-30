-- Prove2me | Theorems.hex_30.hex_b7.Thm_Kyprianou_Ch04_localThresholdIntegralRightV1
-- name    : Kyprianou.Ch04.localThresholdIntegralRightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:20:32.803662+00:00
-- url     : https://prove2.me/theorems/30b75aa2-84b2-4b4c-ad85-1bbabfc8680e
-- title:
--   localThresholdIntegralRightV1
-- statement:
--   Right continuity in a threshold on a finite lower band.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch04.localThresholdIntegralRightV1 {E : Type} [MeasurableSpace E] (μ : Measure E)
    (D : Set E) (hD : MeasurableSet D) (x g : E → ℝ)
    (hx : Measurable x) (hg : Measurable g) (c a K : ℝ) (hca : c < a)
    (hfin : μ (D ∩ {z | c < x z}) < ⊤)
    (hbound : ∀ z ∈ D, ‖g z‖ ≤ K) :
    ContinuousWithinAt (fun r : ℝ => ∫ z in D ∩ {z | r < x z}, g z ∂μ) (Ici a) a := by
  sorry
