-- Prove2me | Theorems.hex_3c.hex_8e.Thm_SquareMaximality_ClosedWalk_closedWordCount_even
-- name    : SquareMaximality.ClosedWalk.closedWordCount_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:19:45.996958+00:00
-- url     : https://prove2.me/theorems/3c8ebaca-0029-5aed-bed6-0f1c9a821a6b
-- title:
--   Closed Walk: closed Word Count even
-- statement:
--   The exact even coefficient formula `w_(2a) = choose(2a,a)^2`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Counts.lean#L142-L147
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Counts.lean#L142-L147

import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic
import Definitions.hex_32.hex_63.Def_SquareMaximality_ClosedWalk_Counts
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.closedWordCount_even (a : ℕ) :
    closedWordCount (2 * a) = (Nat.choose (2 * a) a) ^ 2 := by sorry
