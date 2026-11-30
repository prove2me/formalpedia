-- Prove2me | solution 1 for Matrix.apply_rightSingularVectorBasis_eq_zero_of_singularValues_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:42:49.020668+00:00
-- url     : https://prove2.me/submissions/dd718ccd-01af-4319-84df-48ab90bec190

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_96.hex_14.Thm_Matrix_adjoint_comp_self_apply_rightSingularVectorBasis
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i = 0) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) = 0 := by
  have hker :
      A.rightSingularVectorBasis i ∈
        (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin).ker := by
    have hzero : A.toEuclideanLin.singularValues (i : ℕ) = 0 := by
      simpa [Matrix.singularValues] using hi
    rw [LinearMap.mem_ker]
    rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
    simp [hzero]
  have hkerA : A.rightSingularVectorBasis i ∈ A.toEuclideanLin.ker := by
    simpa [LinearMap.ker_adjoint_comp_self] using hker
  exact LinearMap.mem_ker.mp hkerA
end Matrix
