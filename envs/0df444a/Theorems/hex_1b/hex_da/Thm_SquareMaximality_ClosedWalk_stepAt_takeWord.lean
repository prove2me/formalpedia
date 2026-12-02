-- Prove2me | Theorems.hex_1b.hex_da.Thm_SquareMaximality_ClosedWalk_stepAt_takeWord
-- name    : SquareMaximality.ClosedWalk.stepAt_takeWord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:33:40.078081+00:00
-- url     : https://prove2.me/theorems/1bda9dca-00e9-54ed-bf13-bee54ca03037
-- title:
--   Closed Walk: step At take Word
-- statement:
--   The Closed Walk construction uses the step At take Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L88-L90
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneFirstHit.lean#L88-L90

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.stepAt_takeWord {n t j : ℕ} (ω : Word n) (ht : t ≤ n) (hj : j < t) :
    stepAt (takeWord ω ht) j = stepAt ω j := by sorry
