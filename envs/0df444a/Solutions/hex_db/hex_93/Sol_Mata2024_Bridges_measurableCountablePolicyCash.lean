-- Prove2me | solution 1 for Mata2024.Bridges.measurableCountablePolicyCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:22.055575+00:00
-- url     : https://prove2.me/submissions/2f535267-da48-46e3-bf92-3d25662486ba

import Theorems.hex_6f.hex_b2.Thm_Mata2024_Bridges_switchAdmissibleStartingShift
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E C : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace C] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (j : E) (z : ℕ→ℝ) (ρ : ℕ→Policy Ω) (hρ : ∀ n,switchAdmissible S j (z n) (ρ n))
    (y : C→ℝ) (hmY : Measurable y) (k : C→ℕ) (hmK : Measurable k)
    (hK : ∀ c, y c ≤ z (k c)) :
    let τ (c : C) : Policy Ω := ⟨(ρ (k c)).L,fun t ω => (ρ (k c)).R t ω+(z (k c)-y c)⟩
    (∀ c, switchAdmissible S j (y c) (τ c)) ∧
    (∀ c, switchNPV S j (τ c).R = switchNPV S j (ρ (k c)).R+ENNReal.ofReal (z (k c)-y c)) ∧
    Measurable (fun c => switchNPV S j (τ c).L) ∧ Measurable (fun c => switchNPV S j (τ c).R) := by
  dsimp only
  letI : IsProbabilityMeasure (S.Pmap j) := (hS.2.2.1 j).2.1
  let τ (c : C) : Policy Ω := ⟨(ρ (k c)).L,fun t ω => (ρ (k c)).R t ω+(z (k c)-y c)⟩
  have H (c : C) := (Mata2024.Bridges.switchAdmissibleStartingShift S j (y c) (z (k c)) (hK c)).2
    (ρ (k c)) (hρ (k c))
  refine ⟨fun c => (H c).1,fun c => (H c).2,?_,?_⟩
  · exact (measurable_of_countable (fun n => switchNPV S j (ρ n).L)).comp hmK
  · simp_rw [fun c => (H c).2]
    exact ((measurable_of_countable (fun n => switchNPV S j (ρ n).R)).comp hmK).add
      (ENNReal.measurable_ofReal.comp (((measurable_of_countable z).comp hmK).sub hmY))
