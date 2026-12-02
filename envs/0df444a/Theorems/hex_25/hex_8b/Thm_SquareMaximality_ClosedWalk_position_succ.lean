-- Prove2me | Theorems.hex_25.hex_8b.Thm_SquareMaximality_ClosedWalk_position_succ
-- name    : SquareMaximality.ClosedWalk.position_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:59.794961+00:00
-- url     : https://prove2.me/theorems/258bb50e-6083-5888-ad5d-d2ab4a93dcf9
-- title:
--   Closed Walk: position succ
-- statement:
--   The Closed Walk construction uses the position succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L69-L72
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L69-L72

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.position_succ {n t : ℕ} (ω : Word n) (ht : t < n) :
    position ω (t + 1) = position ω t + (ω ⟨t, ht⟩).vector := by sorry
