-- Prove2me | solution 1 for Matrix.hasEigenvalue_adjoint_comp_self_sq_singularValues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:42:21.682816+00:00
-- url     : https://prove2.me/submissions/8d76e0a8-c00f-49c3-96eb-36f5d29c5477

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (A : Matrix m n 𝕜) {i : ℕ} (hi : i < Fintype.card n) :
    Module.End.HasEigenvalue (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
      (A.singularValues i ^ 2) := by
  have hfin : i < finrank 𝕜 (EuclideanSpace 𝕜 n) := by
    simpa [finrank_euclideanSpace] using hi
  exact A.toEuclideanLin.hasEigenvalue_adjoint_comp_self_sq_singularValues hfin
end Matrix
