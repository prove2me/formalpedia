-- Prove2me | Theorems.hex_0a.hex_eb.Thm_SquareMaximality_Boundary_DeterminantSeries_det_fourI_sub_eq_prod_eigenvalues
-- name    : SquareMaximality.Boundary.DeterminantSeries.det_fourI_sub_eq_prod_eigenvalues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:00.644181+00:00
-- url     : https://prove2.me/theorems/0aebb629-bb51-5e3f-a551-50245332643e
-- title:
--   Determinant Series: det four I sub eq prod eigenvalues
-- statement:
--   The characteristic polynomial evaluates the shifted determinant at the
--   same eigenvalues.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L107-L125
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/DeterminantSeries.lean#L107-L125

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

theorem SquareMaximality.Boundary.DeterminantSeries.det_fourI_sub_eq_prod_eigenvalues {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Matrix.det ((4 : ℝ) • (1 : Matrix ι ι ℝ) - A) =
      ∏ i, (4 - hA.eigenvalues i) := by sorry
