-- Prove2me | solution 1 for Noba2021.Bridges.lipschitzShiftIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:18:44.481714+00:00
-- url     : https://prove2.me/submissions/9f8d39de-315b-4235-8277-1b798befe964

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (w : ℝ → ℝ)
    (L : ℝ≥0) (hw : LipschitzWith L w) (x : ℝ) :
    Integrable (fun z => w (x+z)) μ := by
  refine ((integrable_const |w x|).add (hμ.abs.const_mul (L:ℝ))).mono'
    (hw.continuous.measurable.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun z => ?_)
  change ‖w (x+z)‖≤|w x|+(L:ℝ)*|z|
  rw [Real.norm_eq_abs]
  have H := hw.norm_sub_le (x+z) x
  simp only [Real.norm_eq_abs,add_sub_cancel_left] at H
  linarith [abs_sub_abs_le_abs_sub (w (x+z)) (w x)]
