-- Prove2me | solution 1 for SquareMaximality.Boundary.card_rootedFaceWalks_eq_closedFaceWalkCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:46:52.468828+00:00
-- url     : https://prove2.me/submissions/e221db8a-b9ab-44ef-8a96-a4376f375da3

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution
    (U : Finset LatticePoint) (n : ℕ) :
    Fintype.card (RootedFaceWalks U n) = closedFaceWalkCount U n := by
  classical
  change Fintype.card (Σ z : {q // q ∈ U},
    {p : (faceGraph U).Walk z z // p.length = n}) = closedFaceWalkCount U n
  rw [closedFaceWalkCount, Fintype.card_sigma]
end SquareMaximality.Boundary
