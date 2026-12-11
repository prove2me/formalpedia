-- Prove2me | Theorems.hex_27.hex_8a.Thm_Mata2024_theorem4_1
-- name    : Mata2024.theorem4_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:24:44.316959+00:00
-- url     : https://prove2.me/theorems/278a31b4-4206-5365-bb96-105ef0f76547
-- title:
--   Theorem 4.1: optimal regime-modulated double barrier
-- statement:
--   Under the finite-state Markov additive model, positive discount and exit rates, finite mean regime and switching increments, the no-driftless-compound-Poisson condition and unbounded-variation resolvent regularity in each regime, an eligible vector of barriers attains the full admissible optimum at every nonnegative reserve and regime.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Theorem 4.1, equation (4.12).

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem theorem4_1 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) :
  ∃ b : E → ℝ, Barriers S b ∧
    ∀ x ≥ 0, ∀ i, switchAdmissible S i x (switchBarrier S i b x) ∧
      switchOpt S β x i = switchValue S β i (switchBarrier S i b x) ∧
      V S β x i = Vb S β b x i := by
  sorry

end Mata2024
