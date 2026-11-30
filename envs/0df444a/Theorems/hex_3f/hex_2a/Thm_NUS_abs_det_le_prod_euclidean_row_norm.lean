-- Prove2me | Theorems.hex_3f.hex_2a.Thm_NUS_abs_det_le_prod_euclidean_row_norm
-- name    : NUS.abs_det_le_prod_euclidean_row_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:09:07.630533+00:00
-- url     : https://prove2.me/theorems/3f2a8da2-c74f-5e9e-9740-789b50c43f52
-- title:
--   NUS: abs det le prod euclidean row norm
-- statement:
--   Hadamard's determinant inequality, in the row-vector form used below.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L26-L40
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L26-L40

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.abs_det_le_prod_euclidean_row_norm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    |A.det| ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ (Fin d))‖ := by sorry
