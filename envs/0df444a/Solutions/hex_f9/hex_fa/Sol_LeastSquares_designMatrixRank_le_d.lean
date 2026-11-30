-- Prove2me | solution 1 for LeastSquares.designMatrixRank_le_d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:24:14.586817+00:00
-- url     : https://prove2.me/submissions/86747b46-4e47-41c9-8e60-a8a742451e6b

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    designMatrixRank x ≤ d := by
  unfold designMatrixRank designMatrixRangeSubmodule
  calc Module.finrank ℝ (LinearMap.range (designMatrixLinearMap x))
      ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.finrank_range_le _
    _ = d := by simp only [finrank_euclideanSpace, Fintype.card_fin]
end LeastSquares
