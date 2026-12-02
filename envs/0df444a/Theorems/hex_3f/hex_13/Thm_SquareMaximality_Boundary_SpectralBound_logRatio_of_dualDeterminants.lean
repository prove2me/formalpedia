-- Prove2me | Theorems.hex_3f.hex_13.Thm_SquareMaximality_Boundary_SpectralBound_logRatio_of_dualDeterminants
-- name    : SquareMaximality.Boundary.SpectralBound.logRatio_of_dualDeterminants
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:41.394011+00:00
-- url     : https://prove2.me/theorems/3f13104d-857d-558b-a86e-007f49f5a269
-- title:
--   Spectral Bound: log Ratio of dual Determinants
-- statement:
--   The determinant-series log-ratio theorem with both former spectral
--   hypotheses discharged.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L300-L314
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L300-L314

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Theorems.hex_1b.hex_52.Thm_SquareMaximality_Boundary_DeterminantSeries_logRatio_of_dualDeterminants

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators

theorem SquareMaximality.Boundary.SpectralBound.logRatio_of_dualDeterminants
    {R S : ℕ} {A : Finset Point}
    (d : DeterminantSeries.BoundaryDualDeterminantIdentities R S A) :
    Real.log (tauRect (R + 1) (S + 1) : ℝ) -
        Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
          canonicalBoundary R S A) : ℝ) =
      (markedFaces R S
          (boundaryVacancies R S (encodedVacancies R S A))).card *
          Real.log 4 -
        ∑' a : ℕ, evenPlacementTerm R S
          (boundaryVacancies R S (encodedVacancies R S A)) a := by sorry
