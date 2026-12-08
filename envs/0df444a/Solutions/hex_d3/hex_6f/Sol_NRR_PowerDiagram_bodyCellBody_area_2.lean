-- Prove2me | solution 2 for NRR.PowerDiagram.bodyCellBody_area
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:10:28.692152+00:00
-- url     : https://prove2.me/submissions/6dc94c87-7473-432d-9c31-9830360f6ae6

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
theorem solution (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) (hInt : (interior (bodyCellSet K s w i)).Nonempty) :
    (bodyCellBody K s w i hInt).area = bodyCellArea K s w i := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
