-- Prove2me | Theorems.hex_2d.hex_f4.Thm_SquareMaximality_Dual_card_verticalEdge
-- name    : SquareMaximality.Dual.card_verticalEdge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:34.170247+00:00
-- url     : https://prove2.me/theorems/2df4cf16-af3d-57f2-8a0c-55ee08200068
-- title:
--   Dual: card vertical Edge
-- statement:
--   The Dual construction uses the card vertical Edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L261-L264
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L261-L264

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.card_verticalEdge (r s : ℕ) :
    Fintype.card (VerticalEdge r s) = r * (s - 1) := by sorry
