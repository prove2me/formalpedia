-- Prove2me | Theorems.hex_39.hex_fc.Thm_SquareMaximality_Rectangle_Bulk_tendsto_residualPotential_div_sq
-- name    : SquareMaximality.Rectangle.Bulk.tendsto_residualPotential_div_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:21.035315+00:00
-- url     : https://prove2.me/theorems/39fc0c9d-959d-5893-b01e-3c0ee610653b
-- title:
--   Bulk: tendsto residual Potential div sq
-- statement:
--   The exponentially decaying product correction is negligible per unit area.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L319-L357
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L319-L357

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

theorem SquareMaximality.Rectangle.Bulk.tendsto_residualPotential_div_sq
    (hMatrixTree : RectangleCofactorInput) :
    Tendsto (fun n : ℕ => residualPotential (n + 1) (n + 1) /
      (((n + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by sorry
