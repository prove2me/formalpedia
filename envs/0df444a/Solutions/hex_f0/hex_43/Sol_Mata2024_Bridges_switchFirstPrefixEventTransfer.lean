-- Prove2me | solution 1 for Mata2024.Bridges.switchFirstPrefixEventTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:57.537811+00:00
-- url     : https://prove2.me/submissions/014e90b5-8c48-49fe-b462-d29a2ec53d2d

import Theorems.hex_cd.hex_20.Thm_Mata2024_Bridges_switchFirstIndependentObservation
import Theorems.hex_0b.hex_4e.Thm_Mata2024_Bridges_independentPositiveEventTransfer
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) (G : Set (ℝ≥0→ℝ)) (hG : MeasurableSet G)
    (h : ∀ᵐ ω ∂S.Pmap i, t < S.hold 0 ω → S.driver (0,i) ω ∈ G) :
    ∀ᵐ ω ∂S.Psingle i, (fun s => (S.single i).X s ω) ∈ G := by
  let X (ω : Ω) (s : ℝ≥0) := (S.single i).X s ω
  let P := S.Pmap i
  have H := hS
  obtain ⟨_,_,_,hZ,hD,_,_,_,_,hLaw,_,_,_⟩ := H
  have hmX : Measurable X := measurable_pi_lambda _ (fun s =>
    ((S.single i).adapted s).mono ((S.Fsingle i).le s) le_rfl)
  obtain ⟨hInd,hTail⟩ := Mata2024.Bridges.switchFirstIndependentObservation S hS i
  have hPos : 0 < P (S.hold 0 ⁻¹' Ioi t) :=
    (hTail t).symm ▸ (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hGood := Mata2024.Bridges.independentPositiveEventTransfer P (S.driver (0,i)) (S.hold 0)
    (hD 0 i) (hZ 0).2 hInd G (Ioi t) hG measurableSet_Ioi hPos h
  rw [hLaw i 0 i] at hGood
  exact ae_of_ae_map hmX.aemeasurable hGood
