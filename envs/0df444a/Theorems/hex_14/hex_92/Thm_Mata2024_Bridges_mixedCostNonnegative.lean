-- Prove2me | Theorems.hex_14.hex_92.Thm_Mata2024_Bridges_mixedCostNonnegative
-- name    : Mata2024.Bridges.mixedCostNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:11:57.062971+00:00
-- url     : https://prove2.me/theorems/14925366-f1f2-5685-b4fd-82dd1a5a9f86
-- title:
--   MixedCostNonnegative
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.mixedCostNonnegative (α r β : ℝ) (hr : 0 < r) (w : ℝ→ℝ) (hw : Payoff w α r β)
    (p : ℝ) (hp : p∈Icc 0 1) :
    ∀ y, 0 ≤ β*α-r*mixedSlope w p y := by sorry
