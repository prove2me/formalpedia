-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteNegativePRMWindow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:30:15.087416+00:00
-- url     : https://prove2.me/submissions/eb66e3c4-71e6-4c98-af6f-4299223cc047

import Mathlib
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Theorems.hex_ce.hex_fb.Thm_ProbabilityTheory_measurable_lintegral_poissonRandomMeasure_prmEvalSigma
import Theorems.hex_a0.hex_ef.Thm_RefractedLevy2010_Bridges_integrableOnFinitePoissonRegion
import Theorems.hex_ae.hex_05.Thm_RefractedLevy2010_Bridges_negativePoissonLaplaceFunctional

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} [SigmaFinite ν]
    {K : ℕ → Ω → ℕ} {J : ℕ → ℕ → Ω → ℝ × ℝ}
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P)
    (B : Set ℝ) (hB : MeasurableSet B) (hs : B⊆Iic 0) (hBf : ν B<⊤)
    (s t : ℝ) (hst : s≤t) :
    let H := Ioc s t ×ˢ B
    let G (z : ℝ × ℝ) := ENNReal.ofReal (-z.2)
    let F (ω : Ω) := -(∫⁻ z in H,G z ∂poissonRandomMeasure K J ω).toReal
    Measurable[prmEvalSigma K J (volume.prod ν) H] F ∧
    (∀ᵐ ω ∂P, F ω=∫ z in H,z.2 ∂poissonRandomMeasure K J ω) ∧
    ∀ θ≥0,(∫ ω,Real.exp (θ*F ω) ∂P)=
      Real.exp ((t-s)*(∫ y in B,Real.exp (θ*y)-1 ∂ν)) := by
  intro H G F
  let m := (volume : Measure ℝ).prod ν
  let N := poissonRandomMeasure K J
  have hH : MeasurableSet H := measurableSet_Ioc.prod hB
  have hMF : m H<⊤ := volume_prod_Ioc_prod_lt_top hBf
  have hG : Measurable G := measurable_snd.neg.ennreal_ofReal
  have hG' : Measurable[prmEvalSigma K J m H] (fun ω => ∫⁻ z in H,G z ∂N ω) := by
    simp_rw [← lintegral_indicator hH]
    exact measurable_lintegral_poissonRandomMeasure_prmEvalSigma hH hMF (hG.indicator hH)
      (fun z hz => indicator_of_notMem hz _)
  have hf : Measurable[prmEvalSigma K J m H] F := hG'.ennreal_toReal.neg
  have hfm : Measurable F := hf.mono (prmEvalSigma_le hd.measurable_count hd.measurable_point H) le_rfl
  have hN : ∀ᵐ ω ∂P, N ω H<⊤ :=
    ae_poissonRandomMeasure_apply_lt_top hd hH hMF
  have hI : ∀ᵐ ω ∂P,IntegrableOn (fun z : ℝ × ℝ => z.2) H (N ω) :=
    hN.mono fun ω h => Bridges.integrableOnFinitePoissonRegion K J ω H hH h _ measurable_snd
  have hId : ∀ᵐ ω ∂P,F ω=∫ z in H,z.2 ∂N ω := by
    filter_upwards [hI] with ω hI'
    have hn : 0 ≤ᵐ[(N ω).restrict H] fun z : ℝ × ℝ => -z.2 := by
      filter_upwards [ae_restrict_mem hH (μ := N ω)] with z hz
      exact neg_nonneg.mpr (hs hz.2)
    have he := (ofReal_integral_eq_lintegral_ofReal hI'.neg hn).symm
    change (∫⁻ z in H,G z ∂N ω)=ENNReal.ofReal (∫ z in H,-z.2 ∂N ω) at he
    dsimp only [F]
    rw [he,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),integral_neg,neg_neg]
  refine ⟨hf,hId,?_⟩
  intro θ hθ
  let r (z : ℝ × ℝ) := H.indicator (fun w => θ*w.2) z
  let E (y : ℝ) := Real.exp (θ*y)-1
  have hr : Measurable r := (measurable_snd.const_mul θ).indicator hH
  have hrn (z : ℝ × ℝ) : r z≤0 := by
    by_cases hz : z∈H
    · simpa only [r,indicator_of_mem hz] using mul_nonpos_of_nonneg_of_nonpos hθ (hs hz.2)
    · simp only [r,indicator_of_notMem hz,le_rfl]
  have hEval : ∀ᵐ ω ∂P, (∫ z,r z ∂N ω)=θ*F ω := by
    filter_upwards [hId] with ω he
    rw [he,← integral_const_mul]
    exact integral_indicator hH
  have hE (z : ℝ × ℝ) : Real.exp (r z)-1=H.indicator (fun z => E z.2) z := by
    by_cases hz : z∈H <;> simp [r,E,hz]
  have hy (y : ℝ) (hy : y∈B) : ‖E y‖≤1 := by
    have H : Real.exp (θ*y)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ (hs hy))
    change ‖Real.exp (θ*y)-1‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr H)]
    linarith [Real.exp_nonneg (θ*y)]
  have hi (M : Measure (ℝ × ℝ)) (hM : M H < ⊤) :
      Integrable (fun z => Real.exp (r z)-1) M := by
    simp_rw [hE]
    apply (integrable_indicator_iff hH).mpr
    haveI : IsFiniteMeasure (M.restrict H) := ⟨by rw [Measure.restrict_apply_univ]; exact hM⟩
    apply (integrable_const (1:ℝ)).mono' ((measurable_snd.const_mul θ).exp.sub_const 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hH (μ := M)] with z hz using hy z.2 hz.2
  have hrI : ∀ᵐ ω ∂P,Integrable r (N ω) :=
    hI.mono fun ω h => (integrable_indicator_iff hH).mpr (h.const_mul θ)
  have hRA : AEMeasurable (fun ω => ∫ z,r z ∂N ω) P :=
    ((hfm.const_mul θ).aemeasurable).congr (hEval.mono fun _ h => h.symm)
  have hLap := Bridges.negativePoissonLaplaceFunctional hd r hr hrn hrI (hi m hMF) hRA
  have hμ : (∫ z,Real.exp (r z)-1 ∂m)=(t-s)*∫ y in B,E y ∂ν := by
    simp_rw [hE]
    rw [integral_indicator hH]
    change (∫ z in Ioc s t ×ˢ B,E z.2 ∂volume.prod ν)=_
    have H₁ := (integrable_indicator_iff hH).mp (by simpa only [hE] using hi m hMF)
    change Integrable _ ((volume.prod ν).restrict (Ioc s t ×ˢ B)) at H₁
    rw [← Measure.prod_restrict] at H₁ ⊢
    rw [integral_prod _ H₁]
    change (∫ _ : ℝ in Ioc s t, (∫ y in B,E y ∂ν)) = _
    rw [integral_const]
    simp [measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
  rw [hμ] at hLap
  have hQ : (∫ ω,Real.exp (θ*F ω) ∂P) = ∫ ω,Real.exp (∫ z,r z ∂N ω) ∂P :=
    integral_congr_ae (hEval.mono fun ω h => congrArg Real.exp h.symm)
  rw [hQ]
  simpa only [N,E] using hLap
