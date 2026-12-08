-- Prove2me | solution 3 for NRR.PowerDiagram.bodyCellBody_area
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:33:23.700487+00:00
-- url     : https://prove2.me/submissions/82080230-9b54-4fab-881c-7fc039a642a6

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold bodyCellBody; try unfold area; try unfold bodyCellArea; first | rfl | omega | ring | norm_num | simp_all | grind)
