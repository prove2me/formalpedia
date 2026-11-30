-- Prove2me | solution 1 for Gamma_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:40.515002+00:00
-- url     : https://prove2.me/submissions/bba06bee-cbbb-4542-9cd7-2ad118bd6de2

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h1 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0)]
  rw [Real.Gamma_one_half_eq]
  ring
