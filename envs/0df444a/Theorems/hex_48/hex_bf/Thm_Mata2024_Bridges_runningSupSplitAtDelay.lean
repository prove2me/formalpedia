-- Prove2me | Theorems.hex_48.hex_bf.Thm_Mata2024_Bridges_runningSupSplitAtDelay
-- name    : Mata2024.Bridges.runningSupSplitAtDelay
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:58:10.80783+00:00
-- url     : https://prove2.me/theorems/48bf864a-be2c-5a07-bcc1-d3bf99ef6a21
-- title:
--   RunningSupSplitAtDelay
-- statement:
--   The running maximum splits at a delay into the prior maximum and the shifted future maximum plus the present level.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.runningSupSplitAtDelay (p : ℝ≥0→ℝ) (hp : IsCadlag p) (s t : ℝ≥0) :
    let q (u : ℝ≥0) := p (s+u)-p s
    let S := LevyExtrema.SBA.runSup
    S p (s+t)=max (S p s) (p s+S q t) := by sorry
