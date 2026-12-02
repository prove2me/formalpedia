-- Prove2me | Theorems.hex_06.hex_24.Thm_SquareMaximality_Boundary_SpectralBound_weightedAdjacency_hasEigenvalue
-- name    : SquareMaximality.Boundary.SpectralBound.weightedAdjacency_hasEigenvalue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:53.916162+00:00
-- url     : https://prove2.me/theorems/06240d74-bb0c-5711-8f0f-467075a146c5
-- title:
--   Spectral Bound: weighted Adjacency has Eigenvalue
-- statement:
--   Diagonal rescaling transports every adjacency eigenvalue to
--   `weightedAdjacency`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L217-L263
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L217-L263

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators

theorem SquareMaximality.Boundary.SpectralBound.weightedAdjacency_hasEigenvalue
    {R S : ℕ} {U : Finset LatticePoint}
    (hU : U ⊆ faceIndices R S) (i : {p // p ∈ U}) :
    Module.End.HasEigenvalue (Matrix.toLin' (weightedAdjacency R U))
      (((faceGraph U).isHermitian_adjMatrix ℝ).eigenvalues i) := by sorry
