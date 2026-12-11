-- Prove2me | Theorems.hex_28.hex_32.Thm_Mata2024_Bridges_mixedGInteriorFormula
-- name    : Mata2024.Bridges.mixedGInteriorFormula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:49:05.895572+00:00
-- url     : https://prove2.me/theorems/2832d70c-6563-5cd9-992e-22e2a757a19b
-- title:
--   MixedGInteriorFormula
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

theorem Mata2024.Bridges.mixedGInteriorFormula {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (α b x r β p : ℝ) (hα : 0 < α) (hr : 0 < r) (hβ : 0 < β) (hx : x∈Ioo 0 b)
    (w : ℝ → ℝ) (hw : Payoff w α r β) (hp : p∈Icc 0 1)
    (hTop : mixedG M α r β b p w b=1) :
    mixedG M α r β b p w x =
      phiUp M α b x+β*phiDown M α b x+r*exitOccupation M α b x (rightSlope w) := by sorry
