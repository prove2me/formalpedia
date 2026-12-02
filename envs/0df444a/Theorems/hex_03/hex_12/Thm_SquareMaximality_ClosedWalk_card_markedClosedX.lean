-- Prove2me | Theorems.hex_03.hex_12.Thm_SquareMaximality_ClosedWalk_card_markedClosedX
-- name    : SquareMaximality.ClosedWalk.card_markedClosedX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:38:05.124486+00:00
-- url     : https://prove2.me/theorems/0312543c-8978-5fbf-b50b-a826a3c0c000
-- title:
--   Closed Walk: card marked Closed X
-- statement:
--   The Closed Walk construction uses the card marked Closed X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean#L166-L168
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneMarked.lean#L166-L168

import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.card_markedClosedX (a : ℕ) :
    Fintype.card (MarkedClosedX a) = Nat.choose (2 * (2 * a)) (2 * a) := by sorry
