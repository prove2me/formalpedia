-- Prove2me | Theorems.hex_34.hex_6b.Thm_SquareMaximality_Rectangle_Bulk_tendsto_log_tauRect_square_per_area
-- name    : SquareMaximality.Rectangle.Bulk.tendsto_log_tauRect_square_per_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:20.981703+00:00
-- url     : https://prove2.me/theorems/346b60ec-cb86-5f1a-83f1-9cc723591e6d
-- title:
--   Bulk: tendsto log tau Rect square per area
-- statement:
--   The logarithmic spanning-tree density of square rectangles tends to the
--   square-lattice entropy.  Matrix--Tree is the only hypothesis.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L384-L399
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L384-L399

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

theorem SquareMaximality.Rectangle.Bulk.tendsto_log_tauRect_square_per_area
    (hMatrixTree : RectangleCofactorInput) :
    Tendsto (fun n : ℕ =>
      Real.log (tauRect (n + 1) (n + 1) : ℝ) /
        (((n + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 squareLatticeEntropy) := by sorry
