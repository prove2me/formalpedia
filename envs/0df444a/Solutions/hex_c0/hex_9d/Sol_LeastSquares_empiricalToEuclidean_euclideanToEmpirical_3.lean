-- Prove2me | solution 3 for LeastSquares.empiricalToEuclidean_euclideanToEmpirical
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:05.87201+00:00
-- url     : https://prove2.me/submissions/d5911e6b-38cf-4b0a-b147-35f8633a7259

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
theorem solution (v : EuclideanSpace ℝ (Fin n)) :
    empiricalToEuclidean n (euclideanToEmpirical n v) = v := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold empiricalToEuclidean; try unfold euclideanToEmpirical; first | rfl | omega | ring | norm_num | simp_all | grind)
