-- Prove2me | Theorems.hex_2c.hex_2d.Thm_SquareMaximality_IsRectHull_nonempty
-- name    : SquareMaximality.IsRectHull.nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:57:40.977732+00:00
-- url     : https://prove2.me/theorems/2c2d2ce0-a3e9-5214-b58a-850954eb2624
-- title:
--   Is Rect Hull: nonempty
-- statement:
--   A set admitting a rectangular hull is nonempty.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Hull.lean#L16-L21
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Hull.lean#L16-L21

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.IsRectHull.nonempty
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hHull : IsRectHull S a b r s) :
    S.Nonempty := by sorry
