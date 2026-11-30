-- Prove2me | solution 1 for NRR.PowerDiagram.bodyCellBody_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:27:03.839133+00:00
-- url     : https://prove2.me/submissions/84057b75-adf9-4b1c-a0e0-ee4845e73817

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells

set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) (hInt : (interior (bodyCellSet K s w i)).Nonempty) :
    (bodyCellBody K s w i hInt).area = bodyCellArea K s w i := rfl
end NRR.PowerDiagram
