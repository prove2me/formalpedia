-- Prove2me | Theorems.hex_04.hex_e6.Thm_SquareMaximality_ClosedWalk_oneStepAt_dropLast
-- name    : SquareMaximality.ClosedWalk.oneStepAt_dropLast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:24:47.002779+00:00
-- url     : https://prove2.me/theorems/04e6f858-1a01-5a93-a9b9-fa0164a1c77b
-- title:
--   Closed Walk: one Step At drop Last
-- statement:
--   The Closed Walk construction uses the one Step At drop Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L15-L17
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L15-L17

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.oneStepAt_dropLast {n j : ℕ} (γ : OneWord (n + 1)) (hj : j < n) :
    oneStepAt (dropLast γ) j = oneStepAt γ j := by sorry
