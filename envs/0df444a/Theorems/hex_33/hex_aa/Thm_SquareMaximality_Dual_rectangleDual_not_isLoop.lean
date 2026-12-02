-- Prove2me | Theorems.hex_33.hex_aa.Thm_SquareMaximality_Dual_rectangleDual_not_isLoop
-- name    : SquareMaximality.Dual.rectangleDual_not_isLoop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:21:05.151207+00:00
-- url     : https://prove2.me/theorems/33aa1d38-93bb-5098-a1d7-2cbc985ba98a
-- title:
--   Dual: rectangle Dual not is Loop
-- statement:
--   Nondegenerate rectangular duals have no loops.  Parallel boundary labels
--   are still retained.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L327-L340
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L327-L340

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectangleDual_not_isLoop
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (e : RectangleEdge r s) :
    ¬(rectangleDual r s).IsLoop e := by sorry
