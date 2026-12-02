-- Prove2me | Theorems.hex_1d.hex_03.Thm_SquareMaximality_Dual_verticalLeft_eq_none_iff
-- name    : SquareMaximality.Dual.verticalLeft_eq_none_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:47.568887+00:00
-- url     : https://prove2.me/theorems/1d038283-ef09-51cc-b80b-a775831bc909
-- title:
--   Dual: vertical Left eq none iff
-- statement:
--   Left vertical boundary edges meet the exterior face on the left.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L282-L284
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L282-L284

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.verticalLeft_eq_none_iff {r s : ℕ} (e : VerticalEdge r s) :
    verticalLeft e = none ↔ e.x.1 = 0 := by sorry
