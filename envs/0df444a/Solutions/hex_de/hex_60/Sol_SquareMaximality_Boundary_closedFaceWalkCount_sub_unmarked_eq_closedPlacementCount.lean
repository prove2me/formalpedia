-- Prove2me | solution 1 for SquareMaximality.Boundary.closedFaceWalkCount_sub_unmarked_eq_closedPlacementCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:51:23.528158+00:00
-- url     : https://prove2.me/submissions/a472a95c-1572-42b2-be12-3707f096211b

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Theorems.hex_96.hex_46.Thm_SquareMaximality_Boundary_closedFaceWalkCount_eq_unmarked_add_closedPlacementCount

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    closedFaceWalkCount (faceIndices R S) n -
      closedFaceWalkCount (unmarkedFaces R S V) n =
        closedPlacementCount R S V n := by
  have h := closedFaceWalkCount_eq_unmarked_add_closedPlacementCount R S V n
  omega
end SquareMaximality.Boundary
