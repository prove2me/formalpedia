-- Prove2me | solution 1 for SquareMaximality.Boundary.card_markedFaces_eq_meetingUnitWindows
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:26:16.755566+00:00
-- url     : https://prove2.me/submissions/eceb727a-be27-4892-b553-4c06c1b1a197

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Theorems.hex_6a.hex_43.Thm_SquareMaximality_Boundary_mem_meetingRectangleWindowStarts


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) :
    (markedFaces R S V).card =
      (meetingRectangleWindowStarts R S 1 1 V).card := by
  classical
  apply Finset.card_bij (fun z _ => ⟨z.1, z.2⟩)
  · intro z hz
    rw [mem_meetingRectangleWindowStarts]
    exact mem_markedFaces.mp hz
  · intro z₁ hz₁ z₂ hz₂ h
    have hx : z₁.1 = z₂.1 := congrArg Sigma.fst h
    have hy : z₁.2 = z₂.2 := congrArg (fun z => z.2) h
    exact Prod.ext hx hy
  · rintro ⟨x, y⟩ h
    refine ⟨(x, y), ?_, rfl⟩
    exact mem_markedFaces.mpr (mem_meetingRectangleWindowStarts.mp h)
end SquareMaximality.Boundary
