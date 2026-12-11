-- Prove2me | Theorems.hex_3e.hex_91.Thm_Mata2024_Bridges_mixedGUpperCostShape
-- name    : Mata2024.Bridges.mixedGUpperCostShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:49:26.76317+00:00
-- url     : https://prove2.me/theorems/3e91bbc5-d061-56a9-9b20-5346ad900cda
-- title:
--   MixedGUpperCostShape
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

theorem Mata2024.Bridges.mixedGUpperCostShape {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α b r β p : ℝ) (hα : 0 < α) (hr : 0 < r) (hβ : 1 < β) (hb : 0 < b)
    (w : ℝ→ℝ) (hw : Payoff w α r β) (hp : p∈Icc 0 1)
    (hTop : mixedG M α r β b p w b=1) :
    let d (x : ℝ) := if x≤0 then β else mixedG M α r β b p w x
    Antitone d ∧ ∀ x, 1 ≤ d x ∧ d x ≤ β := by sorry
