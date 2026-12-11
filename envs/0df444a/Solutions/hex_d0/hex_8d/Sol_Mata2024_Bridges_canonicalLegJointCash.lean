-- Prove2me | solution 1 for Mata2024.Bridges.canonicalLegJointCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:52.376903+00:00
-- url     : https://prove2.me/submissions/b9855af5-b3e5-44a2-9e3a-f2535ea58aae

import Theorems.hex_b7.hex_ee.Thm_Mata2024_Bridges_rightContinuousJointEvaluation
import Theorems.hex_87.hex_8c.Thm_Mata2024_Bridges_positiveLegJointCash
import Theorems.hex_2e.hex_0b.Thm_Mata2024_Bridges_jointCadlagVariation
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (z : Ω → ℝ) (hz : Measurable z) (b : ℝ) :
    let y (ω : Ω) (s : ℝ) := if s < 0 then 0 else z ω + X s.toNNReal ω
    let V (t : ℝ≥0) (ω : Ω) := variationOnFromTo (fun s => X s ω) univ 0 t
    let L (p : ℝ≥0×Ω) := if 0 < b then Lst (y p.2) b (p.1 : ℝ) else
      (V p.1 p.2+X p.1 p.2)/2+max (z p.2) 0
    let R (p : ℝ≥0×Ω) := if 0 < b then Rst (y p.2) b (p.1 : ℝ) else
      (V p.1 p.2-X p.1 p.2)/2+max (-z p.2) 0
    Measurable L ∧ Measurable R := by
  dsimp only
  by_cases hb : 0 < b
  · simpa only [if_pos hb] using Mata2024.Bridges.positiveLegJointCash X hX hC z hz b hb
  · simp only [if_neg hb]
    have hRC (ω : Ω) (t : ℝ≥0) := (hC ω t).1
    have hV := Mata2024.Bridges.jointCadlagVariation X hX hRC
    have hU : Measurable (fun p : ℝ≥0×Ω => variationOnFromTo (fun s => X s p.2) univ 0 p.1) := by
      convert ENNReal.measurable_toReal.comp hV using 1
      funext p
      rw [variationOnFromTo.eq_of_le _ _ (show (0:ℝ≥0) ≤ p.1 from bot_le),univ_inter]
      rfl
    have hC0 := Mata2024.Bridges.rightContinuousJointEvaluation X hX hRC
    have hz0 := hz.comp (measurable_snd : Measurable (Prod.snd : ℝ≥0×Ω → Ω))
    exact ⟨((hU.add hC0).div_const _).add (hz0.max measurable_const),
      ((hU.sub hC0).div_const _).add (hz0.neg.max measurable_const)⟩
