-- Prove2me | Theorems.hex_1c.hex_78.Thm_SquareMaximality_Dual_card_boundedFace
-- name    : SquareMaximality.Dual.card_boundedFace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:33.907154+00:00
-- url     : https://prove2.me/theorems/1c78ab4a-614d-5f44-b99c-bb688b1ca049
-- title:
--   Dual: card bounded Face
-- statement:
--   The Dual construction uses the card bounded Face property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L248-L250
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L248-L250

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.card_boundedFace (r s : ℕ) :
    Fintype.card (BoundedFace r s) = (r - 1) * (s - 1) := by sorry
