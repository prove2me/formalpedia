-- Prove2me | Theorems.hex_39.hex_d2.Thm_Mata2024_Bridges_switchPolicyFirstLegAdmissible
-- name    : Mata2024.Bridges.switchPolicyFirstLegAdmissible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:19.723927+00:00
-- url     : https://prove2.me/theorems/39d24b04-9150-59dd-a698-3f59c4f1e562
-- title:
--   Switch Policy First Leg Admissible
-- statement:
--   Switch Policy First Leg Admissible. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.switchPolicyFirstLegAdmissible {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) (x : ℝ)
    (π : Policy Ω) (hp : switchAdmissible S i x π) :
    ∃ L R : ℝ≥0×(ℝ≥0→ℝ)→ℝ, Measurable L ∧ Measurable R ∧
      let X (ω : Ω) (s : ℝ≥0) := (S.single i).X s ω
      let ρ : Policy Ω := ⟨fun t ω => L (t,X ω),fun t ω => R (t,X ω)⟩
      Admissible (S.single i) (S.q i+exitRate S i) x ρ ∧
      stoppedNPV (S.Pmap i) (S.q i) π.L (S.hold 0) = dividendNPV (S.Psingle i) (S.q i+exitRate S i) ρ ∧
      stoppedNPV (S.Pmap i) (S.q i) π.R (S.hold 0) = injectionNPV (S.Psingle i) (S.q i+exitRate S i) ρ ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ t < S.hold 0 ω,
        π.L t ω = L (t,S.driver (0,i) ω) ∧ π.R t ω = R (t,S.driver (0,i) ω)) := by sorry
