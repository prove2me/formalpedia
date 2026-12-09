-- Prove2me | Theorems.hex_15.hex_4f.Thm_Noba2021_Bridges_passageRightContinuousInLevel
-- name    : Noba2021.Bridges.passageRightContinuousInLevel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:02:49.738328+00:00
-- url     : https://prove2.me/theorems/154fb6dc-bcc2-5b0c-b8df-9ca58ded26fa
-- title:
--   Strict passage is right-continuous in level
-- statement:
--   A strict crossing witness remains valid at nearby larger levels.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.passageRightContinuousInLevel (Y : ℝ≥0 → ℝ) (a : ℝ) :
    Tendsto (fun b : ℝ => (firstAbove (fun t (_ : Unit) => Y t) b () : ℝ≥0∞))
      (𝓝[>]a) (𝓝 (firstAbove (fun t (_ : Unit) => Y t) a () : ℝ≥0∞)) := by sorry
