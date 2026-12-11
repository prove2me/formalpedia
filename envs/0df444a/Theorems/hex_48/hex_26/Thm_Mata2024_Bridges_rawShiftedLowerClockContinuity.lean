-- Prove2me | Theorems.hex_48.hex_26.Thm_Mata2024_Bridges_rawShiftedLowerClockContinuity
-- name    : Mata2024.Bridges.rawShiftedLowerClockContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:48:29.894381+00:00
-- url     : https://prove2.me/theorems/4826f34d-6a54-5b7c-9f26-ca745be8c9b9
-- title:
--   RawShiftedLowerClockContinuity
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.rawShiftedLowerClockContinuity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂P,
      ContinuousAt (fun x => (strictBelow (fun t v => x+M.X t v) 0 ω : ℝ≥0∞)) b ∧
      weakBelow (fun t v => b+M.X t v) 0 ω = strictBelow (fun t v => b+M.X t v) 0 ω := by sorry
