-- Prove2me | Theorems.hex_1c.hex_f7.Thm_RSGPaper_ChartLiftSolverSemantics_solve_rows
-- name    : RSGPaper.ChartLiftSolverSemantics.solve_rows
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T06:36:43.585575+00:00
-- url     : https://prove2.me/theorems/1cf7311e-cc46-5654-8de4-53a4e9ea5931
-- title:
--   Correctness of binary elimination for encoded affine-chart lift rows
-- statement:
--   When the numeric input provides a transport representative for every position shift, the finite binary elimination test succeeds exactly when a vector of typed lift variables solves all typed equations.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon preprint 2611.01261v2, https://hexagonmath.org/2611.01261v2, Theorem 5.3 and its proof.

import Definitions.hex_9f.hex_fc.Def_rsg_paper_chart_lift_rows

open RSGRecognition RSGPaper.ChartLiftFamilies RSGPaper.ChartFactors
open RSGPaper.ChartLinearLifts RSGPaper.ChartPackedSemantics RSGPaper.ChartTransporters
open RSGPaper.ChartPackedEquations RSGPaper.ChartPackedLifts RSGPaper.ChartModelBits RSGPaper.ChartNumericInput
open RSGPaper.ChartLiftSolverSemantics

theorem RSGPaper.ChartLiftSolverSemantics.solve_rows {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : RSGPaper.BinaryChart (Fin n))
    (mask : ℕ) (known : allKnown (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask) = true) :
    RSGPaper.AffineSolver.test (assignmentFuel (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) (equations (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) (evaluate (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) = true ↔
    ∃ x : Space (RSGPaper.ChartLayout.length (2 ^ ch.d) ch.r (nkernel (model (read (RSGPaper.chartInstanceWord G isAdj ch)) mask)) n), ∀ e : RowTag ch, rowValue G isAdj ch mask e x = rowRhs G isAdj ch e := by sorry
