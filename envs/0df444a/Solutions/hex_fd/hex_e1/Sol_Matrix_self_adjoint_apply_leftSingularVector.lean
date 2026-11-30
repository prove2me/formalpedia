-- Prove2me | solution 1 for Matrix.self_adjoint_apply_leftSingularVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:00.77381+00:00
-- url     : https://prove2.me/submissions/d3e20047-2dc8-4498-97d5-b57d3ab238ed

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
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) (A.leftSingularVector i) =
      ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.leftSingularVector i := by
  let s : 𝕜 := (A.singularValues i : ℝ)
  let v := A.rightSingularVectorBasis i
  calc
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) (A.leftSingularVector i)
        = s⁻¹ • A.toEuclideanLin
            ((LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) v) := by
          simp [leftSingularVector, LinearMap.comp_apply, s, v]
    _ = s⁻¹ • A.toEuclideanLin (((A.singularValues i ^ 2 : ℝ) : 𝕜) • v) := by
          rw [A.adjoint_comp_self_apply_rightSingularVectorBasis i]
    _ = s⁻¹ • (((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.toEuclideanLin v) := by
          rw [map_smul]
    _ = ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.leftSingularVector i := by
          simp [leftSingularVector, smul_smul, mul_comm, s, v]
end Matrix
