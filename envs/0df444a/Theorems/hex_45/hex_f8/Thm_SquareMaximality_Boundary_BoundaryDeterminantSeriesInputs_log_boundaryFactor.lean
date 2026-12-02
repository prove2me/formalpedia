-- Prove2me | Theorems.hex_45.hex_f8.Thm_SquareMaximality_Boundary_BoundaryDeterminantSeriesInputs_log_boundaryFactor
-- name    : SquareMaximality.Boundary.BoundaryDeterminantSeriesInputs.log_boundaryFactor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:54.691162+00:00
-- url     : https://prove2.me/theorems/45f88f47-c805-565d-85bb-cfa1d1393780
-- title:
--   Boundary Determinant Series Inputs: log boundary Factor
-- statement:
--   The two exact series inputs imply the full boundary logarithmic factor.
--   The finite Euler identity used in the marked-face count is proved in
--   `Boundary.Euler`, so it is no longer an input to this theorem.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantReduction.lean#L113-L198
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantReduction.lean#L113-L198

import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
open SquareMaximality.Boundary.BoundaryDeterminantSeriesInputs
variable {κ : ℝ} {R S : ℕ} {A : Finset Point}

theorem SquareMaximality.Boundary.BoundaryDeterminantSeriesInputs.log_boundaryFactor
    (d : BoundaryDeterminantSeriesInputs κ R S A)
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected) :
    Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
        canonicalBoundary R S A) : ℝ) -
      Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
        -κ * (canonicalBoundary R S A).card := by sorry
