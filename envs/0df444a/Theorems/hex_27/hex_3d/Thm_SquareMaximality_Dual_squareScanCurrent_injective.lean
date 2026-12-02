-- Prove2me | Theorems.hex_27.hex_3d.Thm_SquareMaximality_Dual_squareScanCurrent_injective
-- name    : SquareMaximality.Dual.squareScanCurrent_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:27.010301+00:00
-- url     : https://prove2.me/theorems/273d8755-aacf-511b-8b2e-334a817a9a49
-- title:
--   Dual: square Scan Current injective
-- statement:
--   Different scan translations give different current vertices.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L183-L195
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L183-L195

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareScanCurrent_injective
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) :
    Function.Injective (squareScanCurrent z hx hy hX hY) := by sorry
