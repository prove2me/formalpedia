-- Prove2me | Theorems.hex_1b.hex_52.Thm_SquareMaximality_Boundary_DeterminantSeries_logRatio_of_dualDeterminants
-- name    : SquareMaximality.Boundary.DeterminantSeries.logRatio_of_dualDeterminants
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:42.703156+00:00
-- url     : https://prove2.me/theorems/1b52f8e7-6a1e-5827-8e89-a96abf500aba
-- title:
--   Determinant Series: log Ratio of dual Determinants
-- statement:
--   `BoundaryDeterminantSeriesInputs.logRatio` derived from the two
--   determinant identities, the spectral hypotheses, and the proved
--   trace--walk/reindexing bridge.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L304-L323
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L304-L323

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.DeterminantSeries
open scoped BigOperators

theorem SquareMaximality.Boundary.DeterminantSeries.logRatio_of_dualDeterminants
    {R S : ℕ} {A : Finset Point}
    (d : BoundaryDualDeterminantIdentities R S A)
    (hfull : FaceAdjacencySpectralBound (faceIndices R S))
    (hunmarked : FaceAdjacencySpectralBound
      (unmarkedFaces R S
        (boundaryVacancies R S (encodedVacancies R S A)))) :
    Real.log (tauRect (R + 1) (S + 1) : ℝ) -
        Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          canonicalBoundary R S A) : ℝ) =
      (markedFaces R S
          (boundaryVacancies R S (encodedVacancies R S A))).card *
          Real.log 4 -
        ∑' a : ℕ, evenPlacementTerm R S
          (boundaryVacancies R S (encodedVacancies R S A)) a := by sorry
