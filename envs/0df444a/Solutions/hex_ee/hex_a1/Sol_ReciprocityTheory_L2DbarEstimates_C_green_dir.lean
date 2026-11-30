-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.C.green_dir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:05:20.475987+00:00
-- url     : https://prove2.me/submissions/f137afed-48cd-4430-a064-8e2c7551c0a0

import Definitions.hex_b0.hex_bb.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtCutA
import Definitions.hex_a9.hex_f8.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtCutB
import Theorems.hex_4e.hex_83.Thm_ReciprocityTheory_L2DbarEstimates_C_hasLineDerivAt_halfLogRatioSq_comp
import Theorems.hex_5a.hex_8e.Thm_ReciprocityTheory_L2DbarEstimates_C_hasLineDerivAt_lineFirstVariation
import Theorems.hex_d7.hex_8a.Thm_ReciprocityTheory_L2DbarEstimates_C_integrable_of_bounded_of_isCompact
import Theorems.hex_b4.hex_3e.Thm_ReciprocityTheory_L2DbarEstimates_C_continuousOn_cutComp
import Theorems.hex_30.hex_30.Thm_ReciprocityTheory_L2DbarEstimates_C_abs_mul_two_mul_le
import Theorems.hex_47.hex_c0.Thm_ReciprocityTheory_L2DbarEstimates_C_abs_second_variation_le
import Theorems.hex_46.hex_6e.Thm_ReciprocityTheory_L2DbarEstimates_C_continuousAt_cutP
import Theorems.hex_c5.hex_7b.Thm_ReciprocityTheory_L2DbarEstimates_C_continuousAt_halfLogRatioSqDeriv
import Theorems.hex_82.hex_b7.Thm_ReciprocityTheory_L2DbarEstimates_C_continuousAt_halfLogRatioSqSecondDeriv
import Theorems.hex_53.hex_18.Thm_ReciprocityTheory_L2DbarEstimates_C_measurable_mul_complexLineSecondDeriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal
noncomputable section
variable {n : ℕ}
namespace ReciprocityTheory.L2DbarEstimates.C
theorem _root_.solution {Ω : Set (V n)} {F : V n → ℂ} (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω)
    {T : Set (V n)} (hT : IsCompact T) (hTΩ : T ⊆ Ω) {ψ : V n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψT : tsupport ψ ⊆ T) {ε : ℝ} (hε : 0 < ε) (e : V n) (μ : ℂ) (hμ : ‖μ‖ = 1)
    {M A B : ℝ} (hM : ∀ z ∈ T, ‖F z‖ ≤ M) (hA : ∀ z ∈ T, ‖fderiv ℂ F z e‖ ≤ A)
    (hB : ∀ z ∈ T, ‖complexLineSecondDeriv F z e‖ ≤ B) :
    Integrable (fun z => ψ z * lineSecondVariation ε (F z) (fderiv ℂ F z e * μ) (complexLineSecondDeriv F z e * μ * μ)) ∧
    Integrable (fun z => fderiv ℝ (fun w => fderiv ℝ ψ w (μ • e)) z (μ • e) *
      cutP ε (‖F z‖ ^ 2)) ∧
    Integrable (fun z => fderiv ℝ (fun w => fderiv ℝ ψ w (μ • e)) z (μ • e)) ∧
    (∀ z ∉ T, fderiv ℝ (fun w => fderiv ℝ ψ w (μ • e)) z (μ • e) = 0) ∧
    ∫ z, ψ z * lineSecondVariation ε (F z) (fderiv ℂ F z e * μ) (complexLineSecondDeriv F z e * μ * μ) =
      ∫ z, fderiv ℝ (fun w => fderiv ℝ ψ w (μ • e)) z (μ • e) * cutP ε (‖F z‖ ^ 2) := by
  set v : V n := μ • e with hv
  set D1 : V n → ℝ := fun w => fderiv ℝ ψ w v with hD1
  set D2 : V n → ℝ := fun w => fderiv ℝ D1 w v with hD2
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hD1c : ContDiff ℝ 1 D1 :=
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hD1d : Differentiable ℝ D1 := hD1c.differentiable (by norm_num)
  have hD2c : Continuous D2 := (hD1c.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsD1 : tsupport D1 ⊆ T := by
    have : tsupport D1 ⊆ tsupport (fderiv ℝ ψ) :=
      tsupport_comp_subset (g := fun L : V n →L[ℝ] ℝ => L v) (by simp) _
    exact this.trans ((tsupport_fderiv_subset ℝ).trans hψT)
  have hsD2 : tsupport D2 ⊆ T := by
    have : tsupport D2 ⊆ tsupport (fderiv ℝ D1) :=
      tsupport_comp_subset (g := fun L : V n →L[ℝ] ℝ => L v) (by simp) _
    exact this.trans ((tsupport_fderiv_subset ℝ).trans hsD1)
  have z0 : ∀ {w : V n → ℝ}, tsupport w ⊆ T → ∀ z ∉ T, w z = 0 :=
    fun hw z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hw h))
  have hFc : ContinuousOn F T := hF.continuousOn.mono hTΩ
  have hTm := hT.measurableSet
  have mF : AEStronglyMeasurable F (volume.restrict T) := hFc.aestronglyMeasurable hTm
  have ma : AEStronglyMeasurable (fun z => fderiv ℂ F z e * μ) (volume.restrict T) :=
    ((measurable_fderiv_apply_const ℂ F e).mul_const μ).aestronglyMeasurable
  have cP : ContinuousOn (fun z => cutP ε (‖F z‖ ^ 2)) T :=
    continuousOn_cutComp hFc (fun s hs => continuousAt_cutP (by linarith))
  have cP1 : ContinuousOn (fun z => halfLogRatioSqDeriv ε (‖F z‖ ^ 2)) T :=
    continuousOn_cutComp hFc (fun s hs => continuousAt_halfLogRatioSqDeriv (by linarith))
  have cP2 : ContinuousOn (fun z => halfLogRatioSqSecondDeriv ε (‖F z‖ ^ 2)) T :=
    continuousOn_cutComp hFc (fun s hs => continuousAt_halfLogRatioSqSecondDeriv (by linarith))
  obtain ⟨c0, hc0⟩ := hT.exists_bound_of_continuousOn cP
  obtain ⟨c1, hc1⟩ := hT.exists_bound_of_continuousOn cP1
  obtain ⟨c2, hc2⟩ := hT.exists_bound_of_continuousOn cP2
  have hin : ∀ z ∈ T, |inner ℝ (F z) (fderiv ℂ F z e * μ)| ≤ M * A := fun z hz => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, hμ, mul_one]
    exact mul_le_mul (hM z hz) (hA z hz) (norm_nonneg _) ((norm_nonneg _).trans (hM z hz))
  have hinS : ∀ z ∈ T, |inner ℝ (F z) (complexLineSecondDeriv F z e * μ * μ)| ≤ M * B := fun z hz => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_mul, hμ, mul_one, mul_one]
    exact mul_le_mul (hM z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hM z hz))
  have hinA : ∀ z ∈ T, |inner ℝ (fderiv ℂ F z e * μ) (fderiv ℂ F z e * μ)| ≤ A * A :=
    fun z hz => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, hμ, mul_one]
    exact mul_le_mul (hA z hz) (hA z hz) (norm_nonneg _) ((norm_nonneg _).trans (hA z hz))

  have intP : ∀ w : V n → ℝ, Continuous w → tsupport w ⊆ T →
      Integrable (fun z => w z * cutP ε (‖F z‖ ^ 2)) := by
    intro w hw hwT
    obtain ⟨bw, hbw⟩ := hT.exists_bound_of_continuousOn hw.continuousOn
    refine integrable_of_bounded_of_isCompact hT (hw.aestronglyMeasurable.mul (cP.aestronglyMeasurable hTm))
      (C := bw * c0) (fun z hz => ?_) (fun z hz => by simp [z0 hwT z hz])
    rw [norm_mul]
    exact mul_le_mul (hbw z hz) (hc0 z hz) (norm_nonneg _) ((norm_nonneg _).trans (hbw z hz))
  have intQ1 : ∀ w : V n → ℝ, Continuous w → tsupport w ⊆ T →
      Integrable (fun z => w z * lineFirstVariation ε (F z) (fderiv ℂ F z e * μ)) := by
    intro w hw hwT
    obtain ⟨bw, hbw⟩ := hT.exists_bound_of_continuousOn hw.continuousOn
    refine integrable_of_bounded_of_isCompact hT ?_ (C := bw * (c1 * (2 * (M * A)))) (fun z hz => ?_)
      (fun z hz => by simp [z0 hwT z hz])
    · unfold lineFirstVariation
      exact hw.aestronglyMeasurable.mul ((cP1.aestronglyMeasurable hTm).mul
        (aestronglyMeasurable_const.mul (mF.inner ma)))
    · rw [norm_mul]
      refine mul_le_mul (hbw z hz) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hbw z hz))
      rw [Real.norm_eq_abs]
      exact abs_mul_two_mul_le (by simpa [Real.norm_eq_abs] using hc1 z hz) (hin z hz)
  have intQ2 : ∀ w : V n → ℝ, Continuous w → tsupport w ⊆ T →
      Integrable (fun z => w z * lineSecondVariation ε (F z) (fderiv ℂ F z e * μ) (complexLineSecondDeriv F z e * μ * μ)) := by
    intro w hw hwT
    obtain ⟨bw, hbw⟩ := hT.exists_bound_of_continuousOn hw.continuousOn
    have hid : (fun z => w z * lineSecondVariation ε (F z) (fderiv ℂ F z e * μ) (complexLineSecondDeriv F z e * μ * μ)) =
        fun z => (w z * (halfLogRatioSqSecondDeriv ε (‖F z‖ ^ 2) * (2 * inner ℝ (F z) (fderiv ℂ F z e * μ)) *
          (2 * inner ℝ (F z) (fderiv ℂ F z e * μ))) + w z * (halfLogRatioSqDeriv ε (‖F z‖ ^ 2) *
          (2 * inner ℝ (fderiv ℂ F z e * μ) (fderiv ℂ F z e * μ)))) +
          (((halfLogRatioSqDeriv ε (‖F z‖ ^ 2) * 2 : ℝ) : ℂ) * (μ * μ * (starRingEnd ℂ) (F z)) *
            (((w z : ℝ) : ℂ) * complexLineSecondDeriv F z e)).re := by
      funext z
      unfold lineSecondVariation
      simp only [Complex.inner, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
      ring
    have hS : Measurable (fun z => ((w z : ℝ) : ℂ) * complexLineSecondDeriv F z e) :=
      measurable_mul_complexLineSecondDeriv hΩ hF e (Complex.measurable_ofReal.comp hw.measurable)
        (fun z hz => by
          by_contra h
          exact hz (by simp [z0 hwT z (fun h' => h (hTΩ h'))]))
    have cX : ContinuousOn (fun z => ((halfLogRatioSqDeriv ε (‖F z‖ ^ 2) * 2 : ℝ) : ℂ) *
        (μ * μ * (starRingEnd ℂ) (F z))) T :=
      (Complex.continuous_ofReal.comp_continuousOn (cP1.mul continuousOn_const)).mul
        (continuousOn_const.mul (Complex.continuous_conj.comp_continuousOn hFc))
    refine integrable_of_bounded_of_isCompact hT ?_ (C := bw * (c2 * (2 * (M * A)) * (2 * (M * A)) +
      c1 * (2 * (M * B + A * A)))) (fun z hz => ?_) (fun z hz => by simp [z0 hwT z hz])
    · rw [hid]
      refine ((hw.aestronglyMeasurable.mul (((cP2.aestronglyMeasurable hTm).mul
        (aestronglyMeasurable_const.mul (mF.inner ma))).mul
        (aestronglyMeasurable_const.mul (mF.inner ma)))).add
        (hw.aestronglyMeasurable.mul ((cP1.aestronglyMeasurable hTm).mul
        (aestronglyMeasurable_const.mul (ma.inner ma))))).add ?_
      exact Complex.continuous_re.comp_aestronglyMeasurable
        ((cX.aestronglyMeasurable hTm).mul hS.aestronglyMeasurable)
    · rw [norm_mul]
      refine mul_le_mul (hbw z hz) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hbw z hz))
      rw [Real.norm_eq_abs]
      unfold lineSecondVariation
      exact abs_second_variation_le (by simpa [Real.norm_eq_abs] using hc1 z hz)
        (by simpa [Real.norm_eq_abs] using hc2 z hz) (hin z hz) (hinS z hz) (hinA z hz)
  refine ⟨intQ2 ψ hψd.continuous hψT, intP D2 hD2c hsD2,
    hD2c.integrable_of_hasCompactSupport (IsCompact.of_isClosed_subset hT (isClosed_tsupport _) hsD2),
    z0 hsD2, ?_⟩

  have ibp1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := ψ) (f' := D1)
    (g := fun w => lineFirstVariation ε (F w) (fderiv ℂ F w e * μ))
    (g' := fun z => lineSecondVariation ε (F z) (fderiv ℂ F z e * μ) (complexLineSecondDeriv F z e * μ * μ)) (v := v)
    (by simpa using intQ1 D1 hD1d.continuous hsD1)
    (by simpa using intQ2 ψ hψd.continuous hψT)
    (by simpa using intQ1 ψ hψd.continuous hψT)
    (fun x _ => (hψd x).hasFDerivAt.hasLineDerivAt v)
    (fun x hx => hasLineDerivAt_lineFirstVariation hΩ hF (hTΩ (hψT hx)) hε e μ)
  have ibp2 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := D1) (f' := D2)
    (g := fun w => cutP ε (‖F w‖ ^ 2))
    (g' := fun w => lineFirstVariation ε (F w) (fderiv ℂ F w e * μ)) (v := v)
    (by simpa using intP D2 hD2c hsD2)
    (by simpa using intQ1 D1 hD1d.continuous hsD1)
    (by simpa using intP D1 hD1d.continuous hsD1)
    (fun x _ => (hD1d x).hasFDerivAt.hasLineDerivAt v)
    (fun x hx => hasLineDerivAt_halfLogRatioSq_comp hΩ hF (hTΩ (hsD1 hx)) hε e μ)
  simp only [ContinuousLinearMap.mul_apply'] at ibp1 ibp2
  rw [ibp1, ibp2, neg_neg]
end ReciprocityTheory.L2DbarEstimates.C
