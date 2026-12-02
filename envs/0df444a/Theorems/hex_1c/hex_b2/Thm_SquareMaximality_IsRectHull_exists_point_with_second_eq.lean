-- Prove2me | Theorems.hex_1c.hex_b2.Thm_SquareMaximality_IsRectHull_exists_point_with_second_eq
-- name    : SquareMaximality.IsRectHull.exists_point_with_second_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:10:17.972528+00:00
-- url     : https://prove2.me/theorems/1cb2a7b8-4238-5660-9e40-351768a88159
-- title:
--   Is Rect Hull: exists point with second eq
-- statement:
--   Every row of a connected set occurs between the two extreme rows of its
--   minimal rectangular hull.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L93-L109
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L93-L109

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.IsRectHull.exists_point_with_second_eq
    {S : Finset Point} {r s : ℕ}
    (hHull : IsRectHull S 0 0 r s)
    (hconn : (inducedGrid S).Connected)
    {y : ℤ} (hy0 : 0 ≤ y) (hys : y < s) :
    ∃ p ∈ S, p.2 = y := by sorry
