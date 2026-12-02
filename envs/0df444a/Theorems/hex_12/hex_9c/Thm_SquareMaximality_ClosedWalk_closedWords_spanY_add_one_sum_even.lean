-- Prove2me | Theorems.hex_12.hex_9c.Thm_SquareMaximality_ClosedWalk_closedWords_spanY_add_one_sum_even
-- name    : SquareMaximality.ClosedWalk.closedWords_spanY_add_one_sum_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:38:39.032973+00:00
-- url     : https://prove2.me/theorems/129c7210-16d2-5d46-98f5-4a4dd8b74c2b
-- title:
--   Closed Walk: closed Words span Y add one sum even
-- statement:
--   The Closed Walk construction uses the closed Words span Y add one sum even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Symmetry.lean#L132-L136
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Symmetry.lean#L132-L136

import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.closedWords_spanY_add_one_sum_even (a : ℕ) :
    ∑ ω ∈ closedWords (2 * a), (spanY ω + 1) =
      Nat.choose (2 * (2 * a)) (2 * a) := by sorry
