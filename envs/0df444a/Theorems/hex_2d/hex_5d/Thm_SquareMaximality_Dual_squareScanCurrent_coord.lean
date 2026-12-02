-- Prove2me | Theorems.hex_2d.hex_5d.Thm_SquareMaximality_Dual_squareScanCurrent_coord
-- name    : SquareMaximality.Dual.squareScanCurrent_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:14.899376+00:00
-- url     : https://prove2.me/theorems/2d5d116d-0c7f-530a-96f4-755ab51d5af0
-- title:
--   Dual: square Scan Current coord
-- statement:
--   The Dual construction uses the square Scan Current coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L174-L180
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L174-L180

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareScanCurrent_coord
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y) :
    squareGridCoord n (squareScanCurrent z hx hy hX hY d) =
      (z.1 + 1 + d.1.1, z.2 + d.2.1) := by sorry

attribute [defeq] SquareMaximality.Dual.squareScanCurrent_coord
