-- Prove2me | solution 1 for Mata2024.Bridges.switchChooseRegimeBenchmark
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:56:33.814434+00:00
-- url     : https://prove2.me/submissions/b2d69c58-b95b-4186-8be0-40ca06409950

import Theorems.hex_f4.hex_71.Thm_Mata2024_Bridges_positiveRegimeBenchmarkMoment
import Theorems.hex_95.hex_e7.Thm_Mata2024_Bridges_zeroRegimeBenchmarkMoment
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (b : E → ℝ) (hb : Barriers S b) :
    ∃ (G : E → ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞) (C : E → ℝ≥0∞),
      (∀ j, Measurable (G j)) ∧ (∀ j, C j < ⊤) ∧
      (∀ j (T : ℝ≥0), (∫⁻ ω,G j (T,fun t => (S.single j).X t ω) ∂S.Psingle j) ≤ C j*(1+(T : ℝ≥0∞))) ∧
      ∀ j (T : ℝ≥0) (X : ℝ≥0 → ℝ), IsCadlag X → X 0 = 0 →
        (b j = 0 → LocallyBoundedVariationOn X univ) →
        ENNReal.ofReal (if 0 < b j then Rst (fun t => if t < 0 then 0 else X t.toNNReal) (b j) (T : ℝ)
          else (variationOnFromTo X univ 0 T-X T)/2) ≤ G j (T,X) := by
  classical
  have H (j : E) :
      ∃ (G : ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞) (C : ℝ≥0∞), Measurable G ∧ C < ⊤ ∧
      (∀ T : ℝ≥0, (∫⁻ ω,G (T,fun t => (S.single j).X t ω) ∂S.Psingle j) ≤ C*(1+(T : ℝ≥0∞))) ∧
      ∀ (T : ℝ≥0) (X : ℝ≥0 → ℝ), IsCadlag X → X 0 = 0 →
        (b j = 0 → LocallyBoundedVariationOn X univ) →
        ENNReal.ofReal (if 0 < b j then Rst (fun t => if t < 0 then 0 else X t.toNNReal) (b j) (T : ℝ)
          else (variationOnFromTo X univ 0 T-X T)/2) ≤ G (T,X) := by
    letI : IsProbabilityMeasure (S.Psingle j) := (hS.1.2.2.1 j).1
    let M := S.single j
    let N : Noba2021.Model (S.Psingle j) (S.Fsingle j) :=
      ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
    have hm : Integrable (N.X 1) (S.Psingle j) := (hS.2.1 j).1.1
    rcases hb j with hh | ⟨h0,hBV⟩
    · obtain ⟨G,hmG,hG,C,hC,hM⟩ := Mata2024.Bridges.positiveRegimeBenchmarkMoment N hm (b j) hh
      refine ⟨G,C,hmG,hC,hM,fun T X h _ _ => ?_⟩
      simpa only [if_pos hh] using hG T X h
    · obtain ⟨G,hmG,hG,C,hC,hM⟩ := Mata2024.Bridges.zeroRegimeBenchmarkMoment N hm hBV
      refine ⟨G,C,hmG,hC,hM,fun T X h hX hVar => ?_⟩
      simpa only [h0,lt_irrefl,if_false] using hG T X h hX (hVar h0)
  choose G C hm hC hD hG using H
  exact ⟨G,C,hm,hC,hD,hG⟩
