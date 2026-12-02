-- Prove2me | Theorems.hex_03.hex_1e.Thm_SquareMaximality_Rectangle_Bulk_tendsto_trapezoid_succ
-- name    : SquareMaximality.Rectangle.Bulk.tendsto_trapezoid_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:21.086773+00:00
-- url     : https://prove2.me/theorems/031e2951-b02e-5926-b6af-11685fe283ec
-- title:
--   Bulk: tendsto trapezoid succ
-- statement:
--   The composite trapezoidal approximations converge to the kernel integral.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L130-L148
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Bulk.lean#L130-L148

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

theorem SquareMaximality.Rectangle.Bulk.tendsto_trapezoid_succ :
    Tendsto (fun n : ℕ => trapezoid (n + 1)) atTop (𝓝 kernelIntegral) := by sorry
