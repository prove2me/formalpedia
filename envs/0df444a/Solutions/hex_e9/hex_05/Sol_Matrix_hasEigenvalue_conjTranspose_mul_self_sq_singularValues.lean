-- Prove2me | solution 1 for Matrix.hasEigenvalue_conjTranspose_mul_self_sq_singularValues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:25:23.654862+00:00
-- url     : https://prove2.me/submissions/85f5b6f0-d121-42c9-931e-4eea18a9b84a

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Theorems.hex_d1.hex_05.Thm_Matrix_hasEigenvalue_adjoint_comp_self_sq_singularValues
import Theorems.hex_c2.hex_e9.Thm_Matrix_conjTranspose_mul_self_toEuclideanLin

set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution [DecidableEq m]
    (A : Matrix m n 𝕜) {i : ℕ} (hi : i < Fintype.card n) :
    Module.End.HasEigenvalue (Aᴴ * A).toEuclideanLin (A.singularValues i ^ 2) := by
  rw [conjTranspose_mul_self_toEuclideanLin]
  exact A.hasEigenvalue_adjoint_comp_self_sq_singularValues hi
end Matrix
