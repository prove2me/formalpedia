-- Prove2me | Theorems.hex_3f.hex_bd.Thm_SquareMaximality_Boundary_SpectralBound_unmarkedFaces_spectralBound
-- name    : SquareMaximality.Boundary.SpectralBound.unmarkedFaces_spectralBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:48.81215+00:00
-- url     : https://prove2.me/theorems/3fbd5d27-fc85-5203-95ce-c981d1a1b76b
-- title:
--   Spectral Bound: unmarked Faces spectral Bound
-- statement:
--   Removing any collection of marked faces preserves the strict bound.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L293-L296
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L293-L296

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

theorem SquareMaximality.Boundary.SpectralBound.unmarkedFaces_spectralBound (R S : ℕ)
    (V : Finset LatticePoint) :
    DeterminantSeries.FaceAdjacencySpectralBound (unmarkedFaces R S V) := by sorry
