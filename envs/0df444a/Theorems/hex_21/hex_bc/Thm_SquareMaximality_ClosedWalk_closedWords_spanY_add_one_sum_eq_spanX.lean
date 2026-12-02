-- Prove2me | Theorems.hex_21.hex_bc.Thm_SquareMaximality_ClosedWalk_closedWords_spanY_add_one_sum_eq_spanX
-- name    : SquareMaximality.ClosedWalk.closedWords_spanY_add_one_sum_eq_spanX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:38:37.79971+00:00
-- url     : https://prove2.me/theorems/21bc613e-809b-572a-bb10-f4f73098d1c2
-- title:
--   Closed Walk: closed Words span Y add one sum eq span X
-- statement:
--   Horizontal and vertical span masses agree at every length.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Symmetry.lean#L117-L130
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Symmetry.lean#L117-L130

import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.closedWords_spanY_add_one_sum_eq_spanX (n : ℕ) :
    (∑ ω ∈ closedWords n, (spanY ω + 1)) =
      ∑ ω ∈ closedWords n, (spanX ω + 1) := by sorry
