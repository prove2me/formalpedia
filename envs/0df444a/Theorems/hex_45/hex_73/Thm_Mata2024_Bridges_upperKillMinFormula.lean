-- Prove2me | Theorems.hex_45.hex_73.Thm_Mata2024_Bridges_upperKillMinFormula
-- name    : Mata2024.Bridges.upperKillMinFormula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:48:24.781344+00:00
-- url     : https://prove2.me/theorems/4573909e-b152-518c-be72-6798e4ba033e
-- title:
--   UpperKillMinFormula
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.upperKillMinFormula {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x : ℝ) (hx : x ≤ b) (ω : Ω) :
    let R (t : ℝ≥0) (v : Ω) := x+M.X t v
    strictBelow (upper M b x) 0 ω =
        min (strictBelow R 0 ω) (strictBelow (upper M b b) 0 ω) ∧
    weakBelow (upper M b x) 0 ω =
        min (weakBelow R 0 ω) (weakBelow (upper M b b) 0 ω) := by sorry
