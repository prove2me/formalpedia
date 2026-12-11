-- Prove2me | Theorems.hex_24.hex_c8.Thm_Mata2024_Bridges_switchAdaptedPolicyPrefixVersions
-- name    : Mata2024.Bridges.switchAdaptedPolicyPrefixVersions
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.780587+00:00
-- url     : https://prove2.me/theorems/24c83bf3-f1f5-5ba7-9224-897824e9b7a6
-- title:
--   Switch Adapted Policy Prefix Versions
-- statement:
--   Switch Adapted Policy Prefix Versions. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchAdaptedPolicyPrefixVersions {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A : ℝ≥0→Ω→ℝ) (hA : Adapted (S.Fmap i) A) :
    ∃ G : (t : ℝ≥0) → (Iic t → ℝ×E) → ℝ,
      (∀ t, Measurable (G t)) ∧ ∀ t, ∀ᵐ ω ∂S.Pmap i,
        A t ω = G t (fun s => (S.X s.val ω,S.H s.val ω)) := by sorry
