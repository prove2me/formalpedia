-- Prove2me | Theorems.hex_3c.hex_f7.Thm_Mata2024_Bridges_switchPolicyFirstLegCountableLaw
-- name    : Mata2024.Bridges.switchPolicyFirstLegCountableLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:19.917733+00:00
-- url     : https://prove2.me/theorems/3cf77c19-11ed-5373-a00b-de752f348df0
-- title:
--   Switch Policy First Leg Countable Law
-- statement:
--   Switch Policy First Leg Countable Law. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.switchPolicyFirstLegCountableLaw {Ω E D : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [Countable D] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (π : Policy Ω) (hp : switchAdmissible S i x π)
    (d : D → ℝ≥0) :
    ∃ L R : ℝ≥0→(ℝ≥0→ℝ)→ℝ, (∀ t, Measurable (L t)) ∧ (∀ t, Measurable (R t)) ∧
      Adapted (S.Fsingle i) (fun t ω => L t (fun s => (S.single i).X s ω)) ∧
      Adapted (S.Fsingle i) (fun t ω => R t (fun s => (S.single i).X s ω)) ∧
      (∀ᵐ ω ∂S.Pmap i, ∀ k, d k < S.hold 0 ω →
        π.L (d k) ω = L (d k) (S.driver (0,i) ω) ∧ π.R (d k) ω = R (d k) (S.driver (0,i) ω)) ∧
      (∀ᵐ ω ∂S.Psingle i,
        let X (s : ℝ≥0) := (S.single i).X s ω
        (∀ k l, d k ≤ d l → L (d k) X ≤ L (d l) X ∧ R (d k) X ≤ R (d l) X) ∧
        ∀ k, 0 ≤ L (d k) X ∧ 0 ≤ R (d k) X ∧ 0 ≤ x + X (d k)-L (d k) X+R (d k) X) := by sorry
