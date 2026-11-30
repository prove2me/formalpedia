-- Prove2me | solution 1 for LeastSquares.empiricalToEuclidean_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:43.982183+00:00
-- url     : https://prove2.me/submissions/c2796923-87d9-4305-be30-98c04ef74f7c

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (v : EmpiricalSpace n) (i : Fin n) :
    empiricalToEuclidean n v i = v i := rfl
end LeastSquares
