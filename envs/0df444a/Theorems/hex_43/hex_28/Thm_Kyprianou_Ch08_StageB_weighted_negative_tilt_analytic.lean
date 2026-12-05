-- Prove2me | Theorems.hex_43.hex_28.Thm_Kyprianou_Ch08_StageB_weighted_negative_tilt_analytic
-- name    : Kyprianou.Ch08.StageB.weighted_negative_tilt_analytic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:53:03.622673+00:00
-- url     : https://prove2.me/theorems/4328f74b-50e5-538a-a369-aff2db09ff35
-- title:
--   Analytic transform of an integrably weighted negative mark
-- statement:
--   The positive-tilt exponential transform of a nonpositive random variable remains analytic after nonnegative integrable weighting.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_71.hex_00.Thm_Kyprianou_Ch08_StageB_negative_support_real_mgf_analytic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08.StageB
open scoped ENNReal

/-- A nonnegative integrable weighting of a nonpositive mark has a real-analytic
    exponential transform on the positive-tilt halfline. -/

theorem Kyprianou.Ch08.StageB.weighted_negative_tilt_analytic {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (k f : Ω → ℝ) (hk : Measurable k) (hkn : 0 ≤ k) (hIk : Integrable k P)
    (hm : AEMeasurable f P) (hNeg : f ≤ᵐ[P] 0) :
    AnalyticOnNhd ℝ (fun c => ∫ w, k w * Real.exp (c * f w) ∂P) (Ioi 0) := by sorry
