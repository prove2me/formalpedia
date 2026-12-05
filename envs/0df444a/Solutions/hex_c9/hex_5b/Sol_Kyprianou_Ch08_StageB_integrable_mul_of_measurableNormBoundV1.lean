-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.integrable_mul_of_measurableNormBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:34:11.267103+00:00
-- url     : https://prove2.me/submissions/f04b5c98-8d38-4dd5-9eb7-7bbb188ecb0b

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem solution {F G : ℝ → ℝ}
    (hF : Integrable F volume) (hG : Measurable G) (C : ℝ)
    (hGb : ∀ x, ‖G x‖ ≤ C) :
    Integrable (F*G) volume := by
  apply (hF.norm.mul_const C).mono'
    (hF.aestronglyMeasurable.mul hG.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖F x * G x‖ ≤ ‖F x‖ * C
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hGb x) (norm_nonneg _)


