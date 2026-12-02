-- Prove2me | Theorems.hex_3e.hex_3a.Thm_SquareMaximality_Rectangle_Bulk_log_tauRect_square_decomposition
-- name    : SquareMaximality.Rectangle.Bulk.log_tauRect_square_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:17.321534+00:00
-- url     : https://prove2.me/theorems/3e3ad314-e828-5a9b-b4b9-112b7e219748
-- title:
--   Bulk: log tau Rect square decomposition
-- statement:
--   Exact per-area decomposition of the square rectangular product.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L360-L380
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L360-L380

import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Mathlib.Analysis.SumIntegralComparisons
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Bulk
open Filter Set MeasureTheory
open scoped Topology Interval
open Concrete Kernel Trapezoid Product
noncomputable section

theorem SquareMaximality.Rectangle.Bulk.log_tauRect_square_decomposition
    (hMatrixTree : RectangleCofactorInput) (n : ℕ) :
    Real.log (tauRect (n + 1) (n + 1) : ℝ) /
        (((n + 1 : ℕ) : ℝ) ^ 2) =
      spectralBase (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2) +
      C (n + 1) / ((n + 1 : ℕ) : ℝ) +
      residualPotential (n + 1) (n + 1) /
        (((n + 1 : ℕ) : ℝ) ^ 2) := by sorry
