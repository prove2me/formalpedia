-- Prove2me | solution 2 for LeastSquares.empiricalToEuclidean_euclideanToEmpirical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:37.554381+00:00
-- url     : https://prove2.me/submissions/8809c40e-536e-4f4f-9ba0-028e02f7a5bd

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (v : EuclideanSpace ℝ (Fin n)) :
    empiricalToEuclidean n (euclideanToEmpirical n v) = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
