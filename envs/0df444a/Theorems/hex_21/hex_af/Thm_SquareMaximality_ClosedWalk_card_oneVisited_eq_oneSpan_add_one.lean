-- Prove2me | Theorems.hex_21.hex_af.Thm_SquareMaximality_ClosedWalk_card_oneVisited_eq_oneSpan_add_one
-- name    : SquareMaximality.ClosedWalk.card_oneVisited_eq_oneSpan_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:08.678156+00:00
-- url     : https://prove2.me/theorems/21af3e7a-7a0d-5d97-b3ba-1905840b6837
-- title:
--   Closed Walk: card one Visited eq one Span add one
-- statement:
--   The number of visited levels is `span+1`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L92-L99
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L92-L99

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.card_oneVisited_eq_oneSpan_add_one {n : ℕ} (γ : OneWord n) :
    (oneVisited γ).card = oneSpan γ + 1 := by sorry
