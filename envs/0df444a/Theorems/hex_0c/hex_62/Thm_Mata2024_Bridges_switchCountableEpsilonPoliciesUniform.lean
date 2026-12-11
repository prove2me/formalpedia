-- Prove2me | Theorems.hex_0c.hex_62.Thm_Mata2024_Bridges_switchCountableEpsilonPoliciesUniform
-- name    : Mata2024.Bridges.switchCountableEpsilonPoliciesUniform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:20.177803+00:00
-- url     : https://prove2.me/theorems/0c62bbc2-57d6-55a0-adee-1b9acd60d19e
-- title:
--   Switch Countable Epsilon Policies Uniform
-- statement:
--   Switch Countable Epsilon Policies Uniform. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.switchCountableEpsilonPoliciesUniform {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (i : E) (ε : ℝ) (hε : 0 < ε) :
    let δ := ε/(2*β)
    let grid (n : ℕ) := (n:ℝ)*δ
    let pick (x : ℝ) := Nat.ceil (max x 0/δ)
    Measurable pick ∧
    ∃ π : ℕ → Policy Ω, (∀ n, switchAdmissible S i (grid n) (π n)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n, switchNPV S i (π n).R ≤ ENNReal.ofReal C) ∧
      ∀ x : ℝ, let ρ : Policy Ω := ⟨(π (pick x)).L,
        fun t ω => (π (pick x)).R t ω+(grid (pick x)-x)⟩
      switchAdmissible S i x ρ ∧ (affineExtend β (V S β) x i-ε : EReal) ≤ switchValue S β i ρ := by sorry
