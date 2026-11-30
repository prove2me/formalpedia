-- Prove2me | solution 1 for LevyStochCalc.BSDEJ.Generator.exists_progressive_modification_of_adapted_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:39:01.650251+00:00
-- url     : https://prove2.me/submissions/a9e6c77b-7589-445e-8fb0-17070673dd78

import Definitions.hex_2b.hex_af.Def_LevyStochCalc_BSDEJ_ProgressiveDrift_F000
import Theorems.hex_05.hex_f9.Thm_LevyStochCalc_BSDEJ_Generator_measurable_uncurry_leftAverageLimit
import Theorems.hex_0a.hex_89.Thm_LevyStochCalc_Brownian_Ito_progressivelyMeasurable_indicator_Icc
import Theorems.hex_31.hex_cb.Thm_LevyStochCalc_Probability_ProgressivelyMeasurable_limsup
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace LevyStochCalc.BSDEJ.Generator
open LevyStochCalc.BSDEJ.Solves
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {φ : Ω → ℝ → ℝ} {T : ℝ}
theorem _root_.solution (hφm : Measurable (Function.uncurry φ))
    (hφz : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → φ ω s = 0) (hφq : Brownian.Ito.energy P T φ ≠ ⊤)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) T,
      AEStronglyMeasurable[ℱ.rightCont t] (fun ω => ∫ s in Set.Icc (0 : ℝ) t, φ ω s) P)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 ≤ T) :
    ∃ φ' : Ω → ℝ → ℝ, Measurable (Function.uncurry φ') ∧
      Probability.ProgressivelyMeasurable ℱ φ' ∧
      (∀ ω s, s ∉ Set.Icc (0 : ℝ) T → φ' ω s = 0) ∧
      Brownian.Ito.energy P T φ' = Brownian.Ito.energy P T φ ∧
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), φ' p.1 p.2 = φ p.1 p.2 := by
  set G := integrablePaths φ T with hG
  set ψ : Ω → ℝ → ℝ := G.indicator φ with hψ
  have hψm : Measurable (Function.uncurry ψ) := by
    have heq : Function.uncurry ψ = {p : Ω × ℝ | p.1 ∈ G}.indicator (Function.uncurry φ) := by
      funext p
      by_cases hp : p.1 ∈ G
      · have hp' : p ∈ {p : Ω × ℝ | p.1 ∈ G} := hp
        rw [Set.indicator_of_mem hp', Function.uncurry_apply_pair, hψ, Set.indicator_of_mem hp]
        rfl
      · have hp' : p ∉ {p : Ω × ℝ | p.1 ∈ G} := hp
        rw [Set.indicator_of_notMem hp', Function.uncurry_apply_pair, hψ,
          Set.indicator_of_notMem hp]
        rfl
    rw [heq]
    exact hφm.indicator (measurable_fst (measurableSet_integrablePaths hφm))
  have hψz : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → ψ ω s = 0 := by
    intro ω s hs
    by_cases hω : ω ∈ G
    · rw [hψ, Set.indicator_of_mem hω]
      exact hφz ω s hs
    · rw [hψ, Set.indicator_of_notMem hω]
      rfl
  have hψae : ∀ᵐ ω ∂P, ψ ω = φ ω := by
    filter_upwards [ae_mem_integrablePaths hφm hφq] with ω hω
    rw [hψ, Set.indicator_of_mem hω]
  have hψq : Brownian.Ito.energy P T ψ = Brownian.Ito.energy P T φ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hψae] with ω hω
    simp only [hω]
  have hψq' : Brownian.Ito.energy P T ψ ≠ ⊤ := hψq ▸ hφq
  have hae := ae_ae_leftAverageLimit_eq hψm hψz hψq'
  have hprog : Probability.ProgressivelyMeasurable ℱ (leftAverageLimit ψ T) :=
    Brownian.Ito.progressivelyMeasurable_indicator_Icc
      (Probability.ProgressivelyMeasurable.limsup fun n =>
        progressivelyMeasurable_leftAverage_indicator hφm hφz hφq hA hnull hT
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) T
  have hm' := measurable_uncurry_leftAverageLimit hψm T
  refine ⟨leftAverageLimit ψ T, hm', hprog,
    fun ω s hs => leftAverageLimit_of_notMem ψ T hs, ?_, ?_⟩
  · rw [← hψq]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    exact lintegral_congr_ae (hω.mono fun s hs => by simp only [hs])
  · have hset : MeasurableSet {p : Ω × ℝ | leftAverageLimit ψ T p.1 p.2 = φ p.1 p.2} :=
      measurableSet_eq_fun hm' hφm
    refine (Measure.ae_prod_iff_ae_ae hset).mpr ?_
    filter_upwards [hae, hψae] with ω h1 h2
    filter_upwards [h1] with s hs
    rw [hs, h2]
end LevyStochCalc.BSDEJ.Generator
