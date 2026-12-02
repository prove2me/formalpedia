-- Prove2me | Theorems.hex_30.hex_03.Thm_SquareMaximality_Dual_card_horizontalEdge
-- name    : SquareMaximality.Dual.card_horizontalEdge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:35.293194+00:00
-- url     : https://prove2.me/theorems/3003d97e-31ed-5c80-b0b2-f25903f6f6c1
-- title:
--   Dual: card horizontal Edge
-- statement:
--   The Dual construction uses the card horizontal Edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L256-L259
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L256-L259

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.card_horizontalEdge (r s : ℕ) :
    Fintype.card (HorizontalEdge r s) = (r - 1) * s := by sorry
