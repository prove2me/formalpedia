-- Prove2me | Theorems.hex_41.hex_e3.Thm_Mata2024_clock_reduction
-- name    : Mata2024.clock_reduction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:00:46.70749+00:00
-- url     : https://prove2.me/theorems/41e3c6d9-aa87-54d2-a71e-14abb4c394f9
-- title:
--   Equation 2.3: independent exponential horizon reduction
-- statement:
--   The expected discounted payments before the independent exponential horizon equal the infinite-horizon payments with discount $q+r$. The expected discounted terminal reward equals the intensity times its discounted occupation expectation, including signed rewards.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Equation (2.3).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem clock_reduction {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (x : ℝ) (π : Policy Ω) (hp : Admissible M (q+r) x π) (T : Ω → ℝ≥0) (hT : IsClock M r T) :
  stoppedNPV P q π.L T = dividendNPV P (q+r) π ∧
    stoppedNPV P q π.R T = injectionNPV P (q+r) π ∧
    stoppedReward M q x π w T = (r : EReal)*terminalReward M (q+r) x π w := by
  sorry

end Mata2024
