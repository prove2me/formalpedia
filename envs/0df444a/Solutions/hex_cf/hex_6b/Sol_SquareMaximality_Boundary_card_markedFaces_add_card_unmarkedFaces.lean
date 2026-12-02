-- Prove2me | solution 1 for SquareMaximality.Boundary.card_markedFaces_add_card_unmarkedFaces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:26:59.806156+00:00
-- url     : https://prove2.me/submissions/68a9174d-ebe1-4550-a521-7f59d05f5239

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Theorems.hex_41.hex_e0.Thm_SquareMaximality_Boundary_markedFaces_disjoint_unmarkedFaces
import Theorems.hex_7b.hex_b8.Thm_SquareMaximality_Boundary_markedFaces_union_unmarkedFaces

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) :
    (markedFaces R S V).card + (unmarkedFaces R S V).card = R * S := by
  rw [← card_faceIndices R S, ← markedFaces_union_unmarkedFaces R S V,
    Finset.card_union_of_disjoint (markedFaces_disjoint_unmarkedFaces R S V)]
end SquareMaximality.Boundary
