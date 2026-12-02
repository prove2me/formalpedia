-- Prove2me | Theorems.hex_31.hex_c9.Thm_SquareMaximality_ClosedWalk_closedSubtype_visitedX_sum
-- name    : SquareMaximality.ClosedWalk.closedSubtype_visitedX_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:38:05.214526+00:00
-- url     : https://prove2.me/theorems/31c994c3-e8e0-57a6-8abf-9b0af0f29f4d
-- title:
--   Closed Walk: closed Subtype visited X sum
-- statement:
--   The Closed Walk construction uses the closed Subtype visited X sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean#L178-L181
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean#L178-L181

import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.closedSubtype_visitedX_sum (a : ℕ) :
    (∑ ω : { ω : Word (2 * a) // IsClosed ω }, (visitedX ω.1).card) =
      Nat.choose (2 * (2 * a)) (2 * a) := by sorry
