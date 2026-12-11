-- Prove2me | solution 1 for Mata2024.Bridges.switchOptimalValueSlopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:45:40.969872+00:00
-- url     : https://prove2.me/submissions/950f2dec-8f01-4f1c-a424-f8eeeb074922

import Theorems.hex_00.hex_06.Thm_Mata2024_Bridges_switchOptimalValueFinite
import Theorems.hex_6f.hex_b2.Thm_Mata2024_Bridges_switchAdmissibleStartingShift
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (β : ℝ) (hβ : 1 < β) (i : E) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y-x ≤ V S β y i-V S β x i ∧ V S β y i-V S β x i ≤ β*(y-x) := by
  letI : IsProbabilityMeasure (S.Pmap i) := (hS.1.2.2.1 i).2.1
  obtain ⟨_,hFin⟩ := Mata2024.Bridges.switchOptimalValueFinite S hS β hβ i
  have hy : 0 ≤ y := hx.trans hxy
  let δ := y-x
  have hδ : 0 ≤ δ := sub_nonneg.mpr hxy
  have hV (z : ℝ) (hz : 0 ≤ z) (π : Policy Ω) (hp : switchAdmissible S i z π) :
    switchValue S β i π = (((switchNPV S i π.L).toReal-β*(switchNPV S i π.R).toReal) : ℝ) := by
    unfold switchValue
    rw [← EReal.coe_ennreal_toReal ((hFin z hz).2.2 π hp).ne,
      ← EReal.coe_ennreal_toReal hp.2.2.ne,← EReal.coe_mul,← EReal.coe_sub]
  have hLe (z : ℝ) (hz : 0 ≤ z) (π : Policy Ω) (hp : switchAdmissible S i z π) :
      switchValue S β i π ≤ (V S β z i : EReal) := by
    rw [← (hFin z hz).1]
    exact le_iSup (fun ρ : {π : Policy Ω // switchAdmissible S i z π} =>
      switchValue S β i ρ.1) ⟨π,hp⟩
  have hOpt (z : ℝ) (hz : 0 ≤ z) (u : ℝ)
      (hu : ∀ π : Policy Ω, switchAdmissible S i z π → switchValue S β i π ≤ (u : EReal)) :
      V S β z i ≤ u := by
    apply EReal.coe_le_coe_iff.mp
    rw [← (hFin z hz).1]
    exact iSup_le (fun π => hu π.1 π.2)
  obtain ⟨hDiv,hInj⟩ := Mata2024.Bridges.switchAdmissibleStartingShift S i x y hxy
  constructor
  · have H : V S β x i ≤ V S β y i-δ := by
      apply hOpt _ hx
      intro π hp
      let ρ : Policy Ω := ⟨fun t ω => π.L t ω+δ,π.R⟩
      obtain ⟨hρ,hC⟩ := hDiv π hp
      change switchAdmissible S i y ρ at hρ
      change switchNPV S i ρ.L = switchNPV S i π.L+ENNReal.ofReal δ at hC
      have hh := hLe y hy ρ hρ
      rw [hV y hy ρ hρ,EReal.coe_le_coe_iff,hC,
        ENNReal.toReal_add ((hFin x hx).2.2 π hp).ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ] at hh
      change (switchNPV S i π.L).toReal+δ-β*(switchNPV S i π.R).toReal ≤ V S β y i at hh
      rw [hV x hx π hp,EReal.coe_le_coe_iff]
      linarith
    linarith
  · have H : V S β y i ≤ V S β x i+β*δ := by
      apply hOpt _ hy
      intro π hp
      let ρ : Policy Ω := ⟨π.L,fun t ω => π.R t ω+δ⟩
      obtain ⟨hρ,hC⟩ := hInj π hp
      change switchAdmissible S i x ρ at hρ
      change switchNPV S i ρ.R = switchNPV S i π.R+ENNReal.ofReal δ at hC
      have hh := hLe x hx ρ hρ
      rw [hV x hx ρ hρ,EReal.coe_le_coe_iff,hC,ENNReal.toReal_add hp.2.2.ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ] at hh
      change (switchNPV S i π.L).toReal-β*((switchNPV S i π.R).toReal+δ) ≤ V S β x i at hh
      rw [hV y hy π hp,EReal.coe_le_coe_iff]
      linarith
    linarith
