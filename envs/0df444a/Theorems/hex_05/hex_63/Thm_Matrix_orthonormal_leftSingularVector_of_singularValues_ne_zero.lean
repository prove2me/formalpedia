-- Prove2me | Theorems.hex_05.hex_63.Thm_Matrix_orthonormal_leftSingularVector_of_singularValues_ne_zero
-- name    : Matrix.orthonormal_leftSingularVector_of_singularValues_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:57.95639+00:00
-- url     : https://prove2.me/theorems/05633d50-dffb-5d33-9dfc-6c4f60b85f39
-- title:
--   Matrix: orthonormal left Singular Vector of singular Values ne zero
-- statement:
--   The left singular vectors indexed by nonzero singular values are orthonormal. Together with the
--   right singular-vector orthonormal basis, this records the orthonormal-family part of HDP
--   Theorem 4.1.1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L275-L310
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L275-L310

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.orthonormal_leftSingularVector_of_singularValues_ne_zero
    (A : Matrix m n 𝕜) :
    Orthonormal 𝕜
      (fun i : { i : Fin (Fintype.card n) // A.singularValues i ≠ 0 } =>
        A.leftSingularVector i) := by sorry
