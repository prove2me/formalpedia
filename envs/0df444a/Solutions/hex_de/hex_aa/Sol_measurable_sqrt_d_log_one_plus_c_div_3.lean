-- Prove2me | solution 3 for measurable_sqrt_d_log_one_plus_c_div
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:39:53.087327+00:00
-- url     : https://prove2.me/submissions/ca762b87-6580-4ce6-ad28-e9bc9f614626

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem solution (d : ℕ) (c : ℝ) :
    Measurable (fun x : ℝ => Real.sqrt (d * Real.log (1 + c / x))) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Real.sqrt; try unfold Real.log; first | fun_prop | continuity | measurability | simp_all | aesop)
