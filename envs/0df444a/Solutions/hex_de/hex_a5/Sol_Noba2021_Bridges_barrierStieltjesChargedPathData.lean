-- Prove2me | solution 1 for Noba2021.Bridges.barrierStieltjesChargedPathData
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:43:03.874143+00:00
-- url     : https://prove2.me/submissions/2bdc1fcd-c8c3-4661-b2ed-5db259673938

import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_35.hex_da.Thm_Noba2021_Bridges_barrierInitialCashWhenAlreadyInBand
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x : ℝ) (hb : Eligible M b) (hx : x∈Icc 0 b) :
    let π := barrier M b x
    ∃ (Y : Ω×ℝ → ℝ) (A B : Ω → StieltjesFunction ℝ), Measurable Y ∧
      ∀ᵐ ω ∂P,
        (∀ t : ℝ≥0, A ω t=π.L t ω ∧ B ω t=π.R t ω ∧ Y (ω,(t:ℝ))=reserve M x π t ω) ∧
        ((A ω).measure=pathMeasure (fun t => π.L t ω)) ∧
        ((B ω).measure=pathMeasure (fun t => π.R t ω)) ∧
        (A ω).measure ⟂ₘ (B ω).measure ∧
        (∀ᵐ s ∂(A ω).measure,Y (ω,s)=b) ∧
        (∀ᵐ s ∂(B ω).measure,Y (ω,s)=0) ∧
        (∀ t, ContinuousWithinAt (fun s => Y (ω,s)) (Ici t) t) ∧
        (∀ t, ∃ l : ℝ,Tendsto (fun s => Y (ω,s)) (𝓝[<] t) (𝓝 l)) ∧
        (∀ t≥0,Y (ω,t)∈Icc 0 b) ∧ π.L 0 ω=0 ∧ π.R 0 ω=0 ∧ Y (ω,0)=x := by
  classical
  let π := barrier M b x
  have H := (Noba2021.reflection_exists P F M b x hb).1
  obtain ⟨Y,hY,hYae⟩ := Noba2021.Bridges.realReserveMeasurableCadlagVersion M π H.1 x
  have hI := Noba2021.Bridges.barrierInitialCashWhenAlreadyInBand M b x hb hx
  let U₀ (ω : Ω) (A : StieltjesFunction ℝ) := (∀ t : ℝ≥0,A t=π.L t ω) ∧ A.measure=pathMeasure (fun t => π.L t ω)
  let V₀ (ω : Ω) (B : StieltjesFunction ℝ) := (∀ t : ℝ≥0,B t=π.R t ω) ∧ B.measure=pathMeasure (fun t => π.R t ω)
  let A (ω : Ω) := if h : ∃ A : StieltjesFunction ℝ, U₀ ω A then h.choose else 0
  let B (ω : Ω) := if h : ∃ B : StieltjesFunction ℝ, V₀ ω B then h.choose else 0
  refine ⟨Y,A,B,hY,?_⟩
  filter_upwards [hYae,hI,H.1.2.2,H.2] with ω ho hInit hp hB
  have hA' : ∃ A : StieltjesFunction ℝ, U₀ ω A := by
    obtain ⟨U,_,hU,hUm⟩ := Noba2021.Bridges.policyRegulatorStieltjes _ hp.1 hp.2.2.1 hp.2.2.2.2.1
    exact ⟨U,hU,hUm⟩
  have hB' : ∃ B : StieltjesFunction ℝ, V₀ ω B := by
    obtain ⟨V,_,hV,hVm⟩ := Noba2021.Bridges.policyRegulatorStieltjes _ hp.2.1 hp.2.2.2.1 hp.2.2.2.2.2
    exact ⟨V,hV,hVm⟩
  have hA : U₀ ω (A ω) := by unfold A; rw [dif_pos hA']; exact hA'.choose_spec
  have hB₀ : V₀ ω (B ω) := by unfold B; rw [dif_pos hB']; exact hB'.choose_spec
  have hY₀ (t : ℝ≥0) : Y (ω,(t:ℝ))=reserve M x π t ω := by simpa only [Real.toNNReal_coe] using ho.1 t t.coe_nonneg
  have hL : ∀ᵐ s ∂(A ω).measure, 0 ≤ s ∧ reserve M x π s.toNNReal ω=b := by
    rw [hA.2]
    exact ae_iff.mpr hB.2.1
  have hR : ∀ᵐ s ∂(B ω).measure, 0 ≤ s ∧ reserve M x π s.toNNReal ω=0 := by
    rw [hB₀.2]
    exact ae_iff.mpr hB.2.2.1
  refine ⟨fun t => ⟨hA.1 t,hB₀.1 t,hY₀ t⟩,hA.2,hB₀.2,?_,
    hL.mono (fun s hs => (ho.1 s hs.1).trans hs.2),
    hR.mono (fun s hs => (ho.1 s hs.1).trans hs.2),ho.2.1,ho.2.2,?_,?_,?_,?_⟩
  · rw [hA.2,hB₀.2]
    exact hB.2.2.2
  · intro t ht
    rw [ho.1 t ht]
    exact hB.1 _
  · exact hInit.1
  · exact hInit.2.1
  · simpa only [NNReal.coe_zero] using (hY₀ 0).trans hInit.2.2
