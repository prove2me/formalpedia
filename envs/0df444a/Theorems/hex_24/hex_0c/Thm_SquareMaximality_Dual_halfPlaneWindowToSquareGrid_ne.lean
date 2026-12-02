-- Prove2me | Theorems.hex_24.hex_0c.Thm_SquareMaximality_Dual_halfPlaneWindowToSquareGrid_ne
-- name    : SquareMaximality.Dual.halfPlaneWindowToSquareGrid_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:34:18.926859+00:00
-- url     : https://prove2.me/theorems/240c23cd-c066-575e-80f3-3db9cfef8e72
-- title:
--   Dual: half Plane Window To Square Grid ne
-- statement:
--   The translated northeast terminal is the north neighbour of the scan
--   current.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappWindowScan.lean#L108-L120
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappWindowScan.lean#L108-L120

import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Theorems.hex_fa.hex_12.Thm_SquareMaximality_Dual_squareScanCurrent_containsUnitSquare

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.halfPlaneWindowToSquareGrid_ne
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y) :
    halfPlaneWindowToSquareGrid z hx hy hX hY d
        (halfPlaneWindowNE z X Y hx hy) =
      unitSquareNECornerVertex
        (squareScanCurrent_containsUnitSquare z hx hy hX hY d) := by sorry
