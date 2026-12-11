-- Prove2me | solution 1 for Mata2024.Bridges.singleBarrierCanonicalCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:07.476484+00:00
-- url     : https://prove2.me/submissions/cc7f9f4d-9d0a-4570-8f7e-ec3818cd29e1

import Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
import Theorems.hex_b2.hex_a6.Thm_Mata2024_Bridges_variableUpperPolicyPathBundle
import Theorems.hex_6d.hex_50.Thm_Mata2024_Bridges_variableUpperStieltjesPairUnique
import Theorems.hex_49.hex_cb.Thm_Mata2024_reflection_exists
import Theorems.hex_19.hex_32.Thm_Noba2021_Bridges_actualBoundedVariation
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (b x : ℝ) (hb : Eligible M b) :
    ∀ᵐ ω ∂P,
      let Y (t : ℝ≥0) := M.X t ω
      let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
      let L (t : ℝ≥0) := if 0 < b then Lst y b (t : ℝ)
        else (variationOnFromTo Y univ 0 t+Y t)/2+max x 0
      let R (t : ℝ≥0) := if 0 < b then Rst y b (t : ℝ)
        else (variationOnFromTo Y univ 0 t-Y t)/2+max (-x) 0
      Y 0 = 0 ∧ IsCadlag Y ∧ (0 < b ∨ b=0 ∧ LocallyBoundedVariationOn Y univ) ∧
        ∃ A B : StieltjesFunction ℝ, (∀ t < 0,A t = 0) ∧ (∀ t < 0,B t = 0) ∧
          (∀ t : ℝ≥0, A t = L t ∧ B t = R t) ∧
          (fun t => (barrier M b x).L t ω) = L ∧ (fun t => (barrier M b x).R t ω) = R := by
  let W : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let π := barrier M b x
  have H := (Mata2024.reflection_exists P F M b x hb).1
  have hVar : ∀ᵐ ω ∂P, 0 < b ∨ b=0 ∧ LocallyBoundedVariationOn (fun t => M.X t ω) univ := by
    rcases hb with h | ⟨h0,h⟩
    · exact ae_of_all _ (fun ω => Or.inl h)
    · exact ((Noba2021.Bridges.actualBoundedVariation P F W).mp h).mono
        (fun _ hw => Or.inr ⟨h0,hw⟩)
  filter_upwards [hVar,M.levy.cadlag_ae,H.1.2.2,H.2] with ω hb' hY hP hBand
  let Y (t : ℝ≥0) := M.X t ω
  let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
  let L (t : ℝ≥0) := if 0 < b then Lst y b (t : ℝ)
    else (variationOnFromTo Y univ 0 t+Y t)/2+max x 0
  let R (t : ℝ≥0) := if 0 < b then Rst y b (t : ℝ)
    else (variationOnFromTo Y univ 0 t-Y t)/2+max (-x) 0
  have h0 : Y 0 = 0 := congrFun M.levy.start_zero ω
  have hb₀ : 0 ≤ b := hb'.elim (fun h => h.le) (fun h => h.1.symm.le)
  obtain ⟨A,B,hA,hB,hAB,hABand,hAC,hBC,hS⟩ :=
    Mata2024.Bridges.canonicalLegStieltjesPair Y h0 hY b x hb'
  obtain ⟨U,V,hU,hV,hUV,hBand',hUc,hVc,hSing⟩ :=
    Mata2024.Bridges.variableUpperPolicyPathBundle (fun t => x+Y t)
      (fun t => π.L t ω) (fun t => π.R t ω) (fun _ => b) (fun _ => hb₀)
      hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1 hP.2.2.2.2.2
      hBand.1 hBand.2.1 hBand.2.2.1 hBand.2.2.2
  obtain ⟨hUeq,hVeq⟩ :=
    Mata2024.Bridges.variableUpperStieltjesPairUnique y (fun _ => b) U V A B
      hU hV hA hB hBand' hABand hUc hVc hAC hBC hSing hS
  refine ⟨h0,hY,hb',A,B,hA,hB,hAB,funext (fun t => ?_),funext (fun t => ?_)⟩
  · exact (hUV t).1.symm.trans (hUeq ▸ (hAB t).1)
  · exact (hUV t).2.symm.trans (hVeq ▸ (hAB t).2)
