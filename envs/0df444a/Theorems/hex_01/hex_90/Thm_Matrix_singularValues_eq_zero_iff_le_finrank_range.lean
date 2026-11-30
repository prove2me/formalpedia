-- Prove2me | Theorems.hex_01.hex_90.Thm_Matrix_singularValues_eq_zero_iff_le_finrank_range
-- name    : Matrix.singularValues_eq_zero_iff_le_finrank_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:46.462867+00:00
-- url     : https://prove2.me/theorems/0190d0b3-741b-55f9-8f70-72c0dfc7c609
-- title:
--   Matrix: singular Values eq zero iff le finrank range
-- statement:
--   A singular value vanishes exactly at or after the rank of the associated linear map.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L152-L154
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L152-L154

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.singularValues_eq_zero_iff_le_finrank_range (A : Matrix m n 𝕜) {i : ℕ} :
    A.singularValues i = 0 ↔ finrank 𝕜 A.toEuclideanLin.range ≤ i := by sorry
