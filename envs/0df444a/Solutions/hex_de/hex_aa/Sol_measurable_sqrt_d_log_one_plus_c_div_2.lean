-- Prove2me | solution 2 for measurable_sqrt_d_log_one_plus_c_div
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:47.676487+00:00
-- url     : https://prove2.me/submissions/ab6c067f-1e07-4e65-98e1-a595153a9a9a

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem solution (d : ℕ) (c : ℝ) :
    Measurable (fun x : ℝ => Real.sqrt (d * Real.log (1 + c / x))) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
