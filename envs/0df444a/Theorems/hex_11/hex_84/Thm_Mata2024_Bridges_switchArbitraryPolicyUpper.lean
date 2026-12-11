-- Prove2me | Theorems.hex_11.hex_84.Thm_Mata2024_Bridges_switchArbitraryPolicyUpper
-- name    : Mata2024.Bridges.switchArbitraryPolicyUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:36:52.173332+00:00
-- url     : https://prove2.me/theorems/118492d5-e139-52ca-8411-9b7b4a3af8aa
-- title:
--   Switch Arbitrary Policy Upper
-- statement:
--   Switch Arbitrary Policy Upper. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem Mata2024.Bridges.switchArbitraryPolicyUpper {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (x : ℝ) (hx : 0 ≤ x) :
    switchOpt S β x i ≤ terminalOpt (S.single i) (S.q i) (exitRate S i) β x
      (fun u => hat S β (V S β) u i) := by sorry
