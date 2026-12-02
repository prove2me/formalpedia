-- Prove2me | solution 1 for SquareMaximality.Dual.squareScanIndex_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:28:50.428791+00:00
-- url     : https://prove2.me/submissions/1541c302-5a72-46f0-8e1e-580bdcc9f9a9

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Theorems.hex_7e.hex_e8.Thm_SquareMaximality_Dual_squareGridIndex_injective
import Theorems.hex_27.hex_3d.Thm_SquareMaximality_Dual_squareScanCurrent_injective

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) :
    Function.Injective (squareScanIndex z hx hy hX hY) :=
  squareGridIndex_injective.comp
    (squareScanCurrent_injective z hx hy hX hY)
end SquareMaximality.Dual
