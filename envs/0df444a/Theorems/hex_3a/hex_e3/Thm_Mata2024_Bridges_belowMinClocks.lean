-- Prove2me | Theorems.hex_3a.hex_e3.Thm_Mata2024_Bridges_belowMinClocks
-- name    : Mata2024.Bridges.belowMinClocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:32:04.695701+00:00
-- url     : https://prove2.me/theorems/3ae318b2-fa58-5dfb-864a-4a619d101d64
-- title:
--   BelowMinClocks
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.belowMinClocks {Ω : Type} (Y Z : ℝ≥0→Ω→ℝ) (a : ℝ) (ω : Ω) :
    let K (t : ℝ≥0) (w : Ω) := min (Y t w) (Z t w)
    strictBelow K a ω = min (strictBelow Y a ω) (strictBelow Z a ω) ∧
      weakBelow K a ω = min (weakBelow Y a ω) (weakBelow Z a ω) := by sorry
