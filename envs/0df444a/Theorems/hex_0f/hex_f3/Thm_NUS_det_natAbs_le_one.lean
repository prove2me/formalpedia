-- Prove2me | Theorems.hex_0f.hex_f3.Thm_NUS_det_natAbs_le_one
-- name    : NUS.det_natAbs_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:20:39.723646+00:00
-- url     : https://prove2.me/theorems/0ff339fb-12b8-566d-8542-da1044ab9513
-- title:
--   NUS: det nat Abs le one
-- statement:
--   **Near-unimodularity bound.**  A square integer matrix whose rows all have entries in
--   `{-1, 0, 1}` with at most one `+1` and at most one `-1` has determinant `0` or `±1`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L204-L285
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L204-L285

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.det_natAbs_le_one : ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ),
    (∀ r, NearUni (A r)) → A.det.natAbs ≤ 1 := by sorry
