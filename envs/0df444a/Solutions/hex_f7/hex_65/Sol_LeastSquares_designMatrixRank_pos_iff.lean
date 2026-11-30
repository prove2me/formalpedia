-- Prove2me | solution 1 for LeastSquares.designMatrixRank_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:39.475591+00:00
-- url     : https://prove2.me/submissions/9fdcbb2a-f480-4f79-ae66-3a7c1117e3ed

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
    0 < designMatrixRank x ↔ ∃ θ, designMatrixMul x θ ≠ 0 := by
  unfold designMatrixRank designMatrixRangeSubmodule
  rw [Module.finrank_pos_iff]
  -- Nontrivial (range X) ↔ ∃ θ, Xθ ≠ 0
  constructor
  · -- Nontrivial (range X) → ∃ θ, Xθ ≠ 0
    intro hnt
    obtain ⟨v, hv_ne⟩ := @exists_ne _ hnt 0
    obtain ⟨θ, hθ_eq⟩ := LinearMap.mem_range.mp v.prop
    use θ
    intro h
    apply hv_ne
    apply Subtype.ext
    simp only [Submodule.coe_zero]
    rw [← hθ_eq]
    exact h
  · -- ∃ θ, Xθ ≠ 0 → Nontrivial (range X)
    intro ⟨θ, hθ⟩
    refine ⟨⟨designMatrixLinearMap x θ, LinearMap.mem_range_self _ θ⟩, 0, ?_⟩
    intro h
    apply hθ
    exact Subtype.ext_iff.mp h
end LeastSquares
