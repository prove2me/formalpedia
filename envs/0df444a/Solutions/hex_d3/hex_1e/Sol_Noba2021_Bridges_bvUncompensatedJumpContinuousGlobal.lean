-- Prove2me | solution 1 for Noba2021.Bridges.bvUncompensatedJumpContinuousGlobal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:13:08.343306+00:00
-- url     : https://prove2.me/submissions/987a056e-1563-42d3-8da2-adb6fc4841e7

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : Integrable (fun z : ℝ => |z|) ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) :
    Continuous (fun x => ∫ z,w (x+z)-w x ∂ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun z => (L:ℝ)*|z|)
  · exact Eventually.of_forall fun s =>
      ((hw.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun s => Eventually.of_forall fun z => by
      have hh := hw.norm_sub_le (s+z) s
      simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hh
  · exact hν.const_mul _
  · exact Eventually.of_forall fun z =>
      ((hw.continuous.comp (continuous_id.add continuous_const)).sub hw.continuous).continuousAt.tendsto
