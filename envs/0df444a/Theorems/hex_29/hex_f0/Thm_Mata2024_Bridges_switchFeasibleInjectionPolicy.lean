-- Prove2me | Theorems.hex_29.hex_f0.Thm_Mata2024_Bridges_switchFeasibleInjectionPolicy
-- name    : Mata2024.Bridges.switchFeasibleInjectionPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:13:17.991533+00:00
-- url     : https://prove2.me/theorems/29f09afd-cc2d-5a43-8697-255430768dab
-- title:
--   An admissible injection-only benchmark for all nonnegative reserves
-- statement:
--   The running supremum of the negative driver keeps reserves nonnegative and has finite discounted injection cash.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchFeasibleInjectionPolicy {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S) (i : E) :
    ∃ π : Policy Ω, (∀ t ω, π.L t ω = 0) ∧ ∀ x ≥ 0, switchAdmissible S i x π := by sorry
