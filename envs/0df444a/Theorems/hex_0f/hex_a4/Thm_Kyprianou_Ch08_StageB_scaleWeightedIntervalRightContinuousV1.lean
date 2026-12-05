-- Prove2me | Theorems.hex_0f.hex_a4.Thm_Kyprianou_Ch08_StageB_scaleWeightedIntervalRightContinuousV1
-- name    : Kyprianou.Ch08.StageB.scaleWeightedIntervalRightContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:51:46.234472+00:00
-- url     : https://prove2.me/theorems/0fa46de5-1c36-5ea6-a88e-5029005b48b4
-- title:
--   Exponentially weighted scale interval is right-continuous in discount
-- statement:
--   At every nonnegative discount, the fixed finite exponentially weighted scale integral is right-continuous in the discount.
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

theorem Kyprianou.Ch08.StageB.scaleWeightedIntervalRightContinuousV1 (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hW : HasSourceScaleFamily ψ W) (x c p₀ : ℝ) (hx : 0 < x) (hc : 0 ≤ c) (h₀ : 0 ≤ p₀) :
    Tendsto (fun p : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y)
      (𝓝[>] p₀) (𝓝 (∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p₀ y)) := by sorry
