-- Prove2me | Theorems.hex_10.hex_80.Thm_SquareMaximality_Boundary_SpectralBound_faceIndices_spectralBound
-- name    : SquareMaximality.Boundary.SpectralBound.faceIndices_spectralBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:47.906436+00:00
-- url     : https://prove2.me/theorems/1080abb5-3463-56ba-aa3a-14f815676dca
-- title:
--   Spectral Bound: face Indices spectral Bound
-- statement:
--   The full rectangular face graph satisfies the strict spectral bound.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L288-L290
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L288-L290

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

theorem SquareMaximality.Boundary.SpectralBound.faceIndices_spectralBound (R S : ℕ) :
    DeterminantSeries.FaceAdjacencySpectralBound (faceIndices R S) := by sorry
