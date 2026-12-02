-- Prove2me | Theorems.hex_18.hex_a0.Thm_SquareMaximality_ClosedWalk_card_bridges_even
-- name    : SquareMaximality.ClosedWalk.card_bridges_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:20:13.542162+00:00
-- url     : https://prove2.me/theorems/18a0de1b-49a0-5831-a59b-d7b140681e66
-- title:
--   Closed Walk: card bridges even
-- statement:
--   The standard bridge count.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/OneDim.lean#L124-L131
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/OneDim.lean#L124-L131

import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.card_bridges_even (a : ℕ) :
    (bridges (2 * a)).card = Nat.choose (2 * a) a := by sorry
