-- Prove2me | Theorems.hex_36.hex_b9.Thm_SquareMaximality_ClosedWalk_closedWords_spanX_add_one_sum_odd
-- name    : SquareMaximality.ClosedWalk.closedWords_spanX_add_one_sum_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:39:11.676993+00:00
-- url     : https://prove2.me/theorems/36b9f443-a306-458f-91ea-67e253e1abb7
-- title:
--   Closed Walk: closed Words span X add one sum odd
-- statement:
--   Odd-length closed-word span sum vanishes because there are no closed words.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean#L210-L213
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean#L210-L213

import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.closedWords_spanX_add_one_sum_odd (a : ℕ) :
    ∑ ω ∈ closedWords (2 * a + 1), (spanX ω + 1) = 0 := by sorry
