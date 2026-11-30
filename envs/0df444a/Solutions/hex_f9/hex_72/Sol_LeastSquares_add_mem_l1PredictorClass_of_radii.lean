-- Prove2me | solution 1 for LeastSquares.add_mem_l1PredictorClass_of_radii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:17:14.798815+00:00
-- url     : https://prove2.me/submissions/4ba8755b-f04b-4d66-817a-130ef4289c16

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Theorems.hex_21.hex_6d.Thm_LeastSquares_l1norm_add_le
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R₁ R₂ : ℝ}
    (hf : f ∈ l1PredictorClass d R₁) (hg : g ∈ l1PredictorClass d R₂) :
    f + g ∈ l1PredictorClass d (R₁ + R₂) := by
  obtain ⟨θ₁, hθ₁_norm, hθ₁_eq⟩ := hf
  obtain ⟨θ₂, hθ₂_norm, hθ₂_eq⟩ := hg
  use θ₁ + θ₂
  constructor
  · -- ‖θ₁ + θ₂‖₁ ≤ R₁ + R₂
    calc l1norm (θ₁ + θ₂) ≤ l1norm θ₁ + l1norm θ₂ := l1norm_add_le θ₁ θ₂
      _ ≤ R₁ + R₂ := add_le_add hθ₁_norm hθ₂_norm
  · ext x
    simp only [Pi.add_apply, hθ₁_eq, hθ₂_eq, inner_add_left]
end LeastSquares
