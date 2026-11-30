-- Prove2me | Theorems.hex_02.hex_f7.Thm_Kyprianou_Ch04_exercise45LocalThresholdIntegralLeftV1
-- name    : Kyprianou.Ch04.exercise45LocalThresholdIntegralLeftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:40:03.299807+00:00
-- url     : https://prove2.me/theorems/02f7893e-6424-4777-8acc-80d1f93eb2d0
-- title:
--   Local strict threshold integrals converge to the closed threshold from below
-- statement:
--   On a finite lower mark band with bounded integrand, strict threshold integrals converge from below to the closed threshold integral.
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Localised strict threshold integrals approach the closed threshold from below. -/
theorem Kyprianou.Ch04.exercise45LocalThresholdIntegralLeftV1 {E : Type} [MeasurableSpace E] (μ : Measure E)
    (D : Set E) (hD : MeasurableSet D) (x g : E → ℝ)
    (hx : Measurable x) (hg : Measurable g) (c a K : ℝ) (hca : c < a)
    (hfin : μ (D ∩ {z | c < x z}) < ⊤)
    (hbound : ∀ z ∈ D, ‖g z‖ ≤ K) :
    Tendsto (fun r : ℝ => ∫ z in D ∩ {z | r < x z}, g z ∂μ)
      (nhdsWithin a (Iio a)) (nhds (∫ z in D ∩ {z | a ≤ x z}, g z ∂μ)) := by
  sorry
