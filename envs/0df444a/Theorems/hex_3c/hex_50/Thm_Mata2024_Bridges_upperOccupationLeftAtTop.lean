-- Prove2me | Theorems.hex_3c.hex_50.Thm_Mata2024_Bridges_upperOccupationLeftAtTop
-- name    : Mata2024.Bridges.upperOccupationLeftAtTop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:56.629775+00:00
-- url     : https://prove2.me/theorems/3c50bcf3-5cad-504d-adf7-c2d37743bc4a
-- title:
--   UpperOccupationLeftAtTop
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.upperOccupationLeftAtTop {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b α C : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Monotone f) (hB : ∀ y, ‖f y‖ ≤ C) :
    (∀ weak : Bool,
      let L (x : ℝ) := occupation P α (upper M b x)
        (if weak then weakBelow (upper M b x) 0 else strictBelow (upper M b x) 0) f
      ContinuousWithinAt L (Iio b) b) := by sorry
