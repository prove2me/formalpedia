-- Prove2me | solution 2 for LeastSquares.empiricalToEuclidean_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:00.289312+00:00
-- url     : https://prove2.me/submissions/7d43a570-7d4f-48d0-b408-57a566008db7

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (v : EmpiricalSpace n) (i : Fin n) :
    empiricalToEuclidean n v i = v i := by 
  rfl
