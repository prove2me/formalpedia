-- Prove2me | solution 1 for measurable_sqrt_d_log_one_plus_c_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:57.400168+00:00
-- url     : https://prove2.me/submissions/52b8866f-1861-43dd-b204-c0526389c7a0

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution (d : ℕ) (c : ℝ) :
    Measurable (fun x : ℝ => Real.sqrt (d * Real.log (1 + c / x))) := by
  apply Measurable.sqrt
  apply Measurable.mul measurable_const
  apply Real.measurable_log.comp
  apply Measurable.add measurable_const
  apply Measurable.div measurable_const measurable_id
