-- Prove2me | Theorems.hex_3d.hex_dd.Thm_SquareMaximality_Dual_verticalLeft_ne_verticalRight
-- name    : SquareMaximality.Dual.verticalLeft_ne_verticalRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:51.588622+00:00
-- url     : https://prove2.me/theorems/3ddd3827-3004-5706-b2b8-1b627f922e10
-- title:
--   Dual: vertical Left ne vertical Right
-- statement:
--   The Dual construction uses the vertical Left ne vertical Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L308-L323
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L308-L323

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.verticalLeft_ne_verticalRight
    {r s : ℕ} (hr : 2 ≤ r) (e : VerticalEdge r s) :
    verticalLeft e ≠ verticalRight e := by sorry
