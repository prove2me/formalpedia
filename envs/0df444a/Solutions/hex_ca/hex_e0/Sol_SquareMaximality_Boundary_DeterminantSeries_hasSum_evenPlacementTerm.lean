-- Prove2me | solution 1 for SquareMaximality.Boundary.DeterminantSeries.hasSum_evenPlacementTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:54:16.416262+00:00
-- url     : https://prove2.me/submissions/9ae9890d-d52f-4c3b-b81d-2e873aaf8e11

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Theorems.hex_4f.hex_af.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_positivePlacementTerm
import Theorems.hex_f8.hex_3e.Thm_SquareMaximality_Boundary_DeterminantSeries_hasSum_evenPlacementTerm_of_hasSum_positive

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.DeterminantSeries
open scoped BigOperators
namespace SquareMaximality.Boundary.DeterminantSeries
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint)
    (hfull : FaceAdjacencySpectralBound (faceIndices R S))
    (hunmarked : FaceAdjacencySpectralBound (unmarkedFaces R S V)) :
    HasSum (evenPlacementTerm R S V)
      ((markedFaces R S V).card * Real.log 4 -
        (Real.log (Matrix.det (fourIminusAdjacency (faceIndices R S))) -
          Real.log (Matrix.det
            (fourIminusAdjacency (unmarkedFaces R S V))))) :=
  hasSum_evenPlacementTerm_of_hasSum_positive
    (hasSum_positivePlacementTerm R S V hfull hunmarked)
end SquareMaximality.Boundary.DeterminantSeries
