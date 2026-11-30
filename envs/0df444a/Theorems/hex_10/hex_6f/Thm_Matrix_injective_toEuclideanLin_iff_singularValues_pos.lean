-- Prove2me | Theorems.hex_10.hex_6f.Thm_Matrix_injective_toEuclideanLin_iff_singularValues_pos
-- name    : Matrix.injective_toEuclideanLin_iff_singularValues_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:49.779605+00:00
-- url     : https://prove2.me/theorems/106f0e45-bca5-56df-b89e-6cabb7020b12
-- title:
--   Matrix: injective to Euclidean Lin iff singular Values pos
-- statement:
--   A matrix has injective associated map iff all domain-indexed singular values are positive.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L157-L160
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L157-L160

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.injective_toEuclideanLin_iff_singularValues_pos (A : Matrix m n 𝕜) :
    Function.Injective A.toEuclideanLin ↔ ∀ i < Fintype.card n, 0 < A.singularValues i := by sorry
