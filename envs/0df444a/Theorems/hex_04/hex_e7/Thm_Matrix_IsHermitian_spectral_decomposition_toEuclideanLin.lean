-- Prove2me | Theorems.hex_04.hex_e7.Thm_Matrix_IsHermitian_spectral_decomposition_toEuclideanLin
-- name    : Matrix.IsHermitian.spectral_decomposition_toEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:26.61251+00:00
-- url     : https://prove2.me/theorems/04e76c6d-37dd-59fa-bc4e-2ac5d5274037
-- title:
--   Is Hermitian: spectral decomposition to Euclidean Lin
-- statement:
--   Matrix-form spectral decomposition of a Hermitian matrix in its orthonormal eigenbasis:
--   the matrix of `A` in that basis is diagonal with the real eigenvalues on the diagonal.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L624-L629
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L624-L629

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
open Matrix.IsHermitian
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

theorem Matrix.IsHermitian.spectral_decomposition_toEuclideanLin :
    letI b := hA.eigenvectorBasisToEuclideanLin.toBasis
    A.toEuclideanLin.toMatrix b b =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvaluesToEuclideanLin) := by sorry
