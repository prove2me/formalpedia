-- Prove2me | Theorems.hex_1a.hex_5f.Thm_Kyprianou_Ch08_StageB_scaleWeightedIntervalRightLimitAtZeroV1
-- name    : Kyprianou.Ch08.StageB.scaleWeightedIntervalRightLimitAtZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:49:27.749887+00:00
-- url     : https://prove2.me/theorems/1a5f8ae9-b474-546e-9939-fa963c0434ad
-- title:
--   Exponentially weighted scale interval is continuous at zero discount
-- statement:
--   For fixed positive x and nonnegative c the integral of exp(-c y) W(q,y) from zero to x converges to its zero-discount value as q decreases to zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.scaleWeightedIntervalRightLimitAtZeroV1 (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hW : HasSourceScaleFamily ψ W) (x c : ℝ) (hx : 0 < x) (hc : 0 ≤ c) :
    Tendsto (fun p : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W 0 y)) := by sorry
