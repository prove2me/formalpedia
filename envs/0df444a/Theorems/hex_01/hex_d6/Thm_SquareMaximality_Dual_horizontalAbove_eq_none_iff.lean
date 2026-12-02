-- Prove2me | Theorems.hex_01.hex_d6.Thm_SquareMaximality_Dual_horizontalAbove_eq_none_iff
-- name    : SquareMaximality.Dual.horizontalAbove_eq_none_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:44.953332+00:00
-- url     : https://prove2.me/theorems/01d61e12-1147-5b12-a62a-68b7e8520126
-- title:
--   Dual: horizontal Above eq none iff
-- statement:
--   Top horizontal boundary edges meet the exterior face above.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L277-L279
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L277-L279

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.horizontalAbove_eq_none_iff {r s : ℕ} (e : HorizontalEdge r s) :
    horizontalAbove e = none ↔ ¬e.y.1 + 1 < s := by sorry
