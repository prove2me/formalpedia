-- Prove2me | solution 1 for SquareMaximality.Boundary.walkMinX_le_walkMaxX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:39:50.286941+00:00
-- url     : https://prove2.me/submissions/2546de71-85c0-4711-80f6-0e1188dae833

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution {n : ℕ} (ω : Word n) : walkMinX ω ≤ walkMaxX ω :=
  Finset.min'_le_max' _ _
end SquareMaximality.Boundary
