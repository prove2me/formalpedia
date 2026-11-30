-- Prove2me | solution 1 for Matrix.conjTranspose_mul_self_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:05:21.577369+00:00
-- url     : https://prove2.me/submissions/f2f6f1c8-5db1-41ef-8176-be22577d4bc5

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
theorem _root_.solution [DecidableEq m] (A : Matrix m n 𝕜) :
    (Aᴴ * A).toEuclideanLin = LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using Matrix.toLin_mul
    (v₁ := (EuclideanSpace.basisFun n 𝕜).toBasis)
    (v₂ := (EuclideanSpace.basisFun m 𝕜).toBasis)
    (v₃ := (EuclideanSpace.basisFun n 𝕜).toBasis) Aᴴ A
end Matrix
