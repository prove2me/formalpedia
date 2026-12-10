-- Prove2me | Theorems.hex_02.hex_a8.Thm_Mata2024_Bridges_drawdownPotentialLimit
-- name    : Mata2024.Bridges.drawdownPotentialLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:23.111855+00:00
-- url     : https://prove2.me/theorems/02a81b38-1a89-5b30-863b-ede9c7e86cb6
-- title:
--   Monotonicity and limit of the shifted drawdown potential
-- statement:
--   Increasing the barrier increases both the killed horizon and the shifted argument of the nonnegative increasing payoff. Dominated convergence gives the limiting perpetual discounted payoff.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.drawdownPotentialLimit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (θ C l : ℝ) (hθ : 0 < θ) (f : ℝ → ℝ) (hf : Measurable f)
    (hF : ∀ x, 0 ≤ f x ∧ f x ≤ C) (hMon : Monotone f) (hLim : Tendsto f atTop (𝓝 l)) :
    MonotoneOn (fun a => Hres M θ a f a) (Ici 0) ∧ Tendsto (fun a => Hres M θ a f a) atTop (𝓝 (l/θ)) := by sorry
