-- Prove2me | solution 1 for LeastSquares.norm_euclidean_eq_sqrt_n_mul_empiricalNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:49.141765+00:00
-- url     : https://prove2.me/submissions/74cdd48a-1ae5-4c96-b7b7-28982584118c

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_85.hex_7c.Thm_LeastSquares_dist_euclidean_eq_sqrt_n_mul_dist_empirical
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
theorem _root_.solution (hn : 0 < n) (v : EmpiricalSpace n) :
    ‖empiricalToEuclidean n v‖ = Real.sqrt n * empiricalNorm n v := by
  have h := dist_euclidean_eq_sqrt_n_mul_dist_empirical hn v 0
  have hzero : empiricalToEuclidean n (0 : EmpiricalSpace n) = 0 := by
    ext i
    rfl
  rw [dist_eq_norm, hzero, sub_zero] at h
  convert h using 2
  · show empiricalNorm n v = empiricalNorm n (v - (0 : EmpiricalSpace n))
    congr 1
    ext i
    exact (sub_zero (v i)).symm
end LeastSquares
