-- Prove2me | Theorems.hex_02.hex_a4.Thm_SquareMaximality_ClosedWalk_closedWordCount_odd
-- name    : SquareMaximality.ClosedWalk.closedWordCount_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:19:36.281443+00:00
-- url     : https://prove2.me/theorems/02a4b060-737a-505c-8280-6554b0f69175
-- title:
--   Closed Walk: closed Word Count odd
-- statement:
--   Equivalently, every odd coefficient `w_(2a+1)` vanishes.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Counts.lean#L158-L159
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Counts.lean#L158-L159

import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.closedWordCount_odd (a : ℕ) : closedWordCount (2 * a + 1) = 0 := by sorry
