-- Prove2me | solution 1 for KLP2012.Bridges.expectedFuturePathReward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:51:14.700171+00:00
-- url     : https://prove2.me/submissions/d57ccc1f-c717-4732-ab09-51c6105805de

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_65.hex_8b.Thm_Kyprianou_Ch10_Bridges_deterministic_future_path_product_law
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s : ℝ≥0) (H : Ω → E) (hH : Measurable[𝓕 s] H)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A)
    (F : E × (ℝ≥0 → ℝ) → ℝ) (hF : Measurable F) (M : ℝ) (hM0 : 0≤M) (hB : ∀ p,‖F p‖≤M) :
    (∫ ω in A,F (H ω,fun u=>X.X (s+u) ω-X.X s ω) ∂P) =
      ∫ ω in A,∫ ξ,F (H ω,fun u=>X.X u ξ) ∂P ∂P := by
  classical
  haveI := X.isProbability
  let H' (ω : Ω) : E×Bool := (H ω,if ω∈A then true else false)
  let g (p : (E×Bool)×(ℝ≥0 → ℝ)) := if p.1.2 then F (p.1.1,p.2) else 0
  let X₀ (ω : Ω) := fun u=>X.X u ω
  let Xs (ω : Ω) := fun u=>X.X (s+u) ω-X.X s ω
  have hH' : Measurable[𝓕 s] H' :=
    hH.prodMk (measurable_const.ite hA measurable_const)
  have hmH : Measurable H' := hH'.mono (𝓕.le s) le_rfl
  have hm0 : Measurable X₀ := measurable_pi_lambda _ (fun t=>(X.adapted t).mono (𝓕.le t) le_rfl)
  have hmS : Measurable Xs := measurable_pi_lambda _ (fun t=>
    ((X.adapted (s+t)).mono (𝓕.le (s+t)) le_rfl).sub ((X.adapted s).mono (𝓕.le s) le_rfl))
  have hmG : Measurable g := by
    apply Measurable.ite
    · exact (measurable_snd.comp measurable_fst) (measurableSet_singleton true)
    · exact hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    · exact measurable_const
  have hLaw := Kyprianou.Ch10.Bridges.deterministic_future_path_product_law P 𝓕 X s H' hH'
  have hI : Integrable g ((P.map H').prod (P.map X₀)) := by
    haveI : IsProbabilityMeasure (P.map H') := Measure.isProbabilityMeasure_map hmH.aemeasurable
    haveI : IsProbabilityMeasure (P.map X₀) := Measure.isProbabilityMeasure_map hm0.aemeasurable
    apply (integrable_const M).mono' hmG.aestronglyMeasurable
    filter_upwards [] with p
    simp only [g]
    split_ifs
    · exact hB _
    · simpa using hM0
  have heq : (∫ ω,g (H' ω,Xs ω) ∂P)=∫ ω,∫ ξ,g (H' ω,X₀ ξ) ∂P ∂P := by
    rw [←integral_map (hmH.prodMk hmS).aemeasurable hmG.aestronglyMeasurable,hLaw,
      integral_prod _ hI,integral_map hmH.aemeasurable]
    · apply integral_congr_ae
      filter_upwards [] with ω
      have hMe : Measurable (fun y=>g (H' ω,y)) := hmG.comp (measurable_const.prodMk measurable_id)
      exact integral_map hm0.aemeasurable hMe.aestronglyMeasurable
    · exact hmG.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [←integral_indicator (𝓕.le s A hA),←integral_indicator (𝓕.le s A hA)]
  convert heq using 1
  · congr 1; funext ω; by_cases H : ω∈A <;> simp [g,H',H,Xs]
  · congr 1; funext ω; by_cases H : ω∈A <;> simp [g,H',H,X₀]
