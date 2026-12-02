-- Prove2me | Theorems.hex_38.hex_1b.Thm_SquareMaximality_ClosedWalk_bridges_span_add_one_sum
-- name    : SquareMaximality.ClosedWalk.bridges_span_add_one_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:34.68115+00:00
-- url     : https://prove2.me/theorems/381b453c-40d5-59c3-a2ea-0ea1e38a056b
-- title:
--   Closed Walk: bridges span add one sum
-- statement:
--   The manuscript's exact one-dimensional bridge-span identity.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L139-L147
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean#L139-L147

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.bridges_span_add_one_sum (a : ℕ) :
    ∑ γ ∈ bridges (2 * a), (oneSpan γ + 1) = 2 ^ (2 * a) := by sorry
