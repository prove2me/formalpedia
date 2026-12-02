-- Prove2me | solution 1 for SquareMaximality.Dual.squareGridCoord_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:20:09.06559+00:00
-- url     : https://prove2.me/submissions/05847a0d-db97-479b-981d-988ebdd4bbea

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution (n : ℕ) (p : Fin n × Fin n) :
    squareGridCoord n p = (p.1.1, p.2.1) :=
  rfl
end SquareMaximality.Dual
