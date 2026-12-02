-- Prove2me | Theorems.hex_0c.hex_b5.Thm_SquareMaximality_Boundary_SpectralBound_faceAdjacencySpectralBound_of_subset
-- name    : SquareMaximality.Boundary.SpectralBound.faceAdjacencySpectralBound_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:10.21292+00:00
-- url     : https://prove2.me/theorems/0cb506dd-99dc-5461-ae21-fc99ab5809ab
-- title:
--   Spectral Bound: face Adjacency Spectral Bound of subset
-- statement:
--   Every induced subgraph of a finite rectangular face grid has all
--   adjacency eigenvalues strictly between `-4` and `4`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L267-L285
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L267-L285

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

theorem SquareMaximality.Boundary.SpectralBound.faceAdjacencySpectralBound_of_subset
    {R S : ℕ} {U : Finset LatticePoint}
    (hU : U ⊆ faceIndices R S) :
    DeterminantSeries.FaceAdjacencySpectralBound U := by sorry
