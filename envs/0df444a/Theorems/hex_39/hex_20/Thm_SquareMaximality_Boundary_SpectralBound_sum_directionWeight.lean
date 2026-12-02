-- Prove2me | Theorems.hex_39.hex_20.Thm_SquareMaximality_Boundary_SpectralBound_sum_directionWeight
-- name    : SquareMaximality.Boundary.SpectralBound.sum_directionWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:31.322017+00:00
-- url     : https://prove2.me/theorems/39202629-bf1d-53a3-bec1-a05efb1ab044
-- title:
--   Spectral Bound: sum direction Weight
-- statement:
--   The Spectral Bound construction uses the sum direction Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L62-L68
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L62-L68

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

theorem SquareMaximality.Boundary.SpectralBound.sum_directionWeight (R : ℕ) (z : LatticePoint) :
    ∑ d : Step, directionWeight R z d = 4 * horizontalWeight R z - 2 := by sorry
