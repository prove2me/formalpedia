-- Prove2me | Theorems.hex_03.hex_1a.Thm_RSGPaper_chart_checker_polytime
-- name    : RSGPaper.chart_checker_polytime
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T05:59:36.753603+00:00
-- url     : https://prove2.me/theorems/031a342c-e040-5942-85d7-b03290c6a3cd
-- title:
--   Polynomial-time check of an affine-chart candidate
-- statement:
--   For either an edge system or a full system, the checker of a single encoded candidate runs in deterministic polynomial time in the encoded input and the candidate index.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon preprint 2611.01261v2, https://hexagonmath.org/2611.01261v2, Theorem 5.3 and its proof.

import Definitions.hex_08.hex_ff.Def_rsg_paper_chart_checker
open OAI.MetricKMedian.Binary.Automatic

theorem RSGPaper.chart_checker_polytime (full : Bool) :
    Poly (fun x : RSGPaper.ChartNumericInput.Input × ℕ =>
      RSGPaper.ChartKernelChecks.test full x.1 x.2) := by sorry
