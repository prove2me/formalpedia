-- Prove2me | solution 1 for RefractedLevy2010.Bridges.compactOccupationDensityLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:11:52.128952+00:00
-- url     : https://prove2.me/submissions/fb414108-21dc-4e80-97d7-a06419e83e0d

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (q : ℝ) (qn : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (M : Set ℝ) (hM : MeasurableSet M) (hMF : volume M < ⊤)
    (hF : ∀ n, HasDensity P U (qn n) T (F n)) (hfm : Measurable f)
    (hOff : ∀ y ∉ M, f y = 0 ∧ ∀ n, F n y = 0)
    (hL : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, F n y ≤ C)
    (hOL : ∀ B : Set ℝ, MeasurableSet B →
      Tendsto (fun n => occupation P U (qn n) T B) atTop (𝓝 (occupation P U q T B))) :
    HasDensity P U q T f := by
  have hAll : ∀ᵐ y ∂volume, ∀ n, 0 ≤ F n y := ae_all_iff.2 (fun n => (hF n).2.1)
  have hN : ∀ᵐ y ∂volume, 0 ≤ f y := hAll.mono fun y hy => ge_of_tendsto' (hL y) hy
  refine ⟨hfm,hN,?_⟩
  intro B hB'
  let D := B ∩ M
  have hD : MeasurableSet D := hB'.inter hM
  have hDF : volume D < ⊤ := (measure_mono inter_subset_right).trans_lt hMF
  have hInt (g : ℝ → ℝ) (hOff' : ∀ y ∉ M, g y = 0) :
      (∫⁻ y in B, ENNReal.ofReal (g y)) = ∫⁻ y in D, ENNReal.ofReal (g y) := by
    have he : (fun y => ENNReal.ofReal (g y)) = M.indicator (fun y => ENNReal.ofReal (g y)) := by
      funext y
      by_cases hy : y ∈ M
      · exact (indicator_of_mem hy (fun z : ℝ => ENNReal.ofReal (g z))).symm
      · simp [indicator_of_notMem hy,hOff' y hy]
    calc
      _ = ∫⁻ y in B,M.indicator (fun z => ENNReal.ofReal (g z)) y := lintegral_congr (congrFun he)
      _ = _ := by rw [lintegral_indicator hM,Measure.restrict_restrict hM,inter_comm M B]
  have hRn (n : ℕ) : occupation P U (qn n) T B = ∫⁻ y in D,ENNReal.ofReal (F n y) :=
    ((hF n).2.2 B hB').trans (hInt _ (fun y hy => (hOff y hy).2 n))
  have hT := hOL B hB'
  simp_rw [hRn] at hT
  obtain ⟨C,_,hC⟩ := hB
  have hDom : Tendsto (fun n => ∫⁻ y in D,ENNReal.ofReal (F n y)) atTop
      (𝓝 (∫⁻ y in D,ENNReal.ofReal (f y))) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal C)
    · exact Eventually.of_forall fun n => (hF n).1.ennreal_ofReal
    · exact hC.mono fun n hn => Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal (hn y)
    · rw [lintegral_const,Measure.restrict_apply_univ]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDF).ne
    · exact Eventually.of_forall fun y => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL y)
  exact (tendsto_nhds_unique hT hDom).trans (hInt _ (fun y hy => (hOff y hy).1)).symm
