-- Prove2me | solution 1 for Arxiv1801_00461.omega_permDev_lower_half_plane
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:00:24.612974+00:00
-- url     : https://prove2.me/submissions/d7f76947-9738-4f27-8383-2bdadca03d0d

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma norm_exp_neg_I_mul_of_im_nonpos {ω : ℂ} (hω : ω.im ≤ 0) {τ : ℝ} (hτ : 0 < τ) :
    ‖Complex.exp (-(Complex.I * ω * τ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (-(Complex.I * ω * (τ : ℂ))).re = ω.im * τ := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hω hτ.le)

private lemma integrableOn_permDev_integrand (eps0 : ℝ) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0)) {ω : ℂ} (hω : ω.im ≤ 0) :
    IntegrableOn (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ)))
      (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun τ : ℝ => |eps0| * |chi τ|) (Set.Ioi 0) :=
    (hchi.norm).const_mul |eps0|
  refine Integrable.mono' hdom ?_ ?_
  · have hmeas1 : AEStronglyMeasurable (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hchi.aestronglyMeasurable.const_mul eps0)
    have hmeas2 : AEStronglyMeasurable (fun τ : ℝ => Complex.exp (-(Complex.I * ω * τ)))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
    exact hmeas1.mul hmeas2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    calc ‖((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ))‖
        = ‖((eps0 * chi τ : ℝ) : ℂ)‖ * ‖Complex.exp (-(Complex.I * ω * τ))‖ := norm_mul _ _
      _ ≤ ‖((eps0 * chi τ : ℝ) : ℂ)‖ * 1 := by
          gcongr
          exact norm_exp_neg_I_mul_of_im_nonpos hω hτ
      _ = |eps0| * |chi τ| := by
          rw [mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]

private lemma differentiableOn_permDev (eps0 : ℝ) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0)) :
    DifferentiableOn ℂ (permDev eps0 chi) {ω : ℂ | ω.im < 0} := by
  intro ω₀ hω₀
  have hc : 0 < -ω₀.im / 2 := by
    have : ω₀.im < 0 := hω₀
    linarith
  set c : ℝ := -ω₀.im / 2
  have hF_meas : ∀ᶠ ω in 𝓝 ω₀, AEStronglyMeasurable
      (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ)))
      (volume.restrict (Set.Ioi 0)) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hchi.aestronglyMeasurable.const_mul eps0)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
  have hF_int : Integrable
      (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω₀ * τ)))
      (volume.restrict (Set.Ioi 0)) :=
    integrableOn_permDev_integrand eps0 chi hchi (le_of_lt hω₀)
  have hF'_meas : AEStronglyMeasurable
      (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ) * (-(Complex.I * (τ : ℂ))) *
        Complex.exp (-(Complex.I * ω₀ * τ)))
      (volume.restrict (Set.Ioi 0)) := by
    have h1 : AEStronglyMeasurable (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hchi.aestronglyMeasurable.const_mul eps0)
    have h2 : Continuous (fun τ : ℝ => -(Complex.I * (τ : ℂ))) :=
      (continuous_const.mul Complex.continuous_ofReal).neg
    have h3 : Continuous (fun τ : ℝ => Complex.exp (-(Complex.I * ω₀ * τ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
    exact (h1.mul h2.aestronglyMeasurable).mul h3.aestronglyMeasurable
  have hbound_int : Integrable (fun τ : ℝ => (|eps0| / c) * |chi τ|)
      (volume.restrict (Set.Ioi 0)) :=
    (hchi.norm).const_mul (|eps0| / c)
  have hbound : ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)), ∀ ω ∈ Metric.ball ω₀ c,
      ‖((eps0 * chi τ : ℝ) : ℂ) * (-(Complex.I * (τ : ℂ))) *
        Complex.exp (-(Complex.I * ω * τ))‖ ≤ (|eps0| / c) * |chi τ| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) ω hω
    have hω_im : ω.im ≤ -c := by
      have hdist : |ω.im - ω₀.im| ≤ ‖ω - ω₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (ω - ω₀)
      have hball : ‖ω - ω₀‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hω
      have : ω.im - ω₀.im < c := (le_abs_self _).trans_lt (hdist.trans_lt hball)
      dsimp only [c] at this ⊢
      linarith
    have hexp_bound : τ * Real.exp (ω.im * τ) ≤ 1 / c := by
      have h1 : ω.im * τ ≤ -(c * τ) := by nlinarith
      have h2 : Real.exp (ω.im * τ) ≤ Real.exp (-(c * τ)) := Real.exp_le_exp.mpr h1
      have h3 : c * τ ≤ Real.exp (c * τ) := by
        have := Real.add_one_le_exp (c * τ)
        linarith
      have h4 : τ * Real.exp (-(c * τ)) ≤ 1 / c := by
        rw [Real.exp_neg, le_div_iff₀ hc]
        have hexp_pos : 0 < Real.exp (c * τ) := Real.exp_pos _
        calc τ * (Real.exp (c * τ))⁻¹ * c = (c * τ) / Real.exp (c * τ) := by ring
          _ ≤ 1 := (div_le_one hexp_pos).mpr h3
      exact (mul_le_mul_of_nonneg_left h2 hτ.le).trans h4
    have hre : (-(Complex.I * ω * (τ : ℂ))).re = ω.im * τ := by
      simp [Complex.mul_re, Complex.mul_im]
    calc ‖((eps0 * chi τ : ℝ) : ℂ) * (-(Complex.I * (τ : ℂ))) *
            Complex.exp (-(Complex.I * ω * τ))‖
        = |eps0| * |chi τ| * τ * Real.exp (ω.im * τ) := by
          rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_mul, abs_of_pos hτ, Complex.norm_exp, hre]
      _ = |eps0| * |chi τ| * (τ * Real.exp (ω.im * τ)) := by ring
      _ ≤ |eps0| * |chi τ| * (1 / c) := by
          gcongr
      _ = (|eps0| / c) * |chi τ| := by ring
  have hderiv : ∀ᵐ τ ∂(volume.restrict (Set.Ioi 0)), ∀ ω ∈ Metric.ball ω₀ c,
      HasDerivAt (fun ω : ℂ => ((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ)))
        (((eps0 * chi τ : ℝ) : ℂ) * (-(Complex.I * (τ : ℂ))) *
          Complex.exp (-(Complex.I * ω * τ))) ω := by
    refine Filter.Eventually.of_forall fun τ ω _ => ?_
    have h1 : HasDerivAt (fun ω : ℂ => -(Complex.I * ω * (τ : ℂ))) (-(Complex.I * (τ : ℂ))) ω := by
      have hm := (hasDerivAt_id ω).const_mul (-(Complex.I * (τ : ℂ)))
      have hmul1 : -(Complex.I * (τ : ℂ)) * 1 = -(Complex.I * (τ : ℂ)) := mul_one _
      rw [hmul1] at hm
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by dsimp only [id]; ring)
    have h2 := h1.cexp
    have h3 := h2.const_mul ((eps0 * chi τ : ℝ) : ℂ)
    have h4 : ((eps0 * chi τ : ℝ) : ℂ) * (Complex.exp (-(Complex.I * ω * (τ : ℂ))) * -(Complex.I * (τ : ℂ))) =
        ((eps0 * chi τ : ℝ) : ℂ) * -(Complex.I * (τ : ℂ)) * Complex.exp (-(Complex.I * ω * (τ : ℂ))) := by
      ring
    rwa [h4] at h3
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ω₀ hc) hF_meas hF_int hF'_meas hbound hbound_int hderiv
  exact hres.2.differentiableAt.differentiableWithinAt

private lemma continuousOn_permDev (eps0 : ℝ) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0)) :
    ContinuousOn (permDev eps0 chi) {ω : ℂ | ω.im ≤ 0} := by
  have hdom : IntegrableOn (fun τ : ℝ => |eps0| * |chi τ|) (Set.Ioi 0) :=
    (hchi.norm).const_mul |eps0|
  refine continuousOn_of_dominated (bound := fun τ : ℝ => |eps0| * |chi τ|) ?_ ?_ hdom ?_
  · intro ω _
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hchi.aestronglyMeasurable.const_mul eps0)).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
  · intro ω hω
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    calc ‖((eps0 * chi τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ))‖
        = |eps0| * |chi τ| * ‖Complex.exp (-(Complex.I * ω * τ))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ ≤ |eps0| * |chi τ| * 1 := by
          gcongr
          exact norm_exp_neg_I_mul_of_im_nonpos hω hτ
      _ = |eps0| * |chi τ| := mul_one _
  · refine Filter.Eventually.of_forall fun τ => ?_
    exact (continuous_const.mul
      (Complex.continuous_exp.comp
        (((continuous_const.mul continuous_id).mul continuous_const).neg))).continuousOn

theorem solution (eps0 : ℝ) (heps0 : 0 < eps0) (chi : ℝ → ℝ)
    (hchi : IntegrableOn chi (Set.Ioi 0)) :
    (∀ ω : ℂ, ω.im ≤ 0 → IntegrableOn
        (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ) * ω * Complex.exp (-(Complex.I * ω * τ)))
        (Set.Ioi 0)) ∧
    (∀ ω : ℂ, ω.im ≤ 0 → Tendsto (fun δ : ℝ => ∫ τ in Set.Ioo δ (1 / δ),
        ((eps0 * chi τ : ℝ) : ℂ) * (ω - Complex.I * δ) *
          Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ)))
        (𝓝[>] 0) (𝓝 (ω * permDev eps0 chi ω))) ∧
    DifferentiableOn ℂ (fun ω : ℂ => ω * permDev eps0 chi ω) {ω : ℂ | ω.im < 0} ∧
    ContinuousOn (fun ω : ℂ => ω * permDev eps0 chi ω) {ω : ℂ | ω.im ≤ 0} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω hω
    have h1 := (integrableOn_permDev_integrand eps0 chi hchi hω).const_mul ω
    refine h1.congr (Filter.Eventually.of_forall fun τ => ?_)
    ring
  · intro ω hω
    have htarget : ω * permDev eps0 chi ω =
        ∫ τ in Set.Ioi (0 : ℝ),
          ((eps0 * chi τ : ℝ) : ℂ) * ω * Complex.exp (-(Complex.I * ω * τ)) := by
      unfold permDev causalFT
      rw [← integral_const_mul]
      congr 1 with τ
      ring
    rw [htarget]
    have hrew : (fun δ : ℝ => ∫ τ in Set.Ioo δ (1 / δ),
          ((eps0 * chi τ : ℝ) : ℂ) * (ω - Complex.I * δ) *
            Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ : ℝ => ∫ τ in Set.Ioi (0 : ℝ),
          (Set.Ioo δ (1 / δ)).indicator
            (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ) * (ω - Complex.I * δ) *
              Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))) τ) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
      have hsub : Set.Ioo δ (1 / δ) ∩ Set.Ioi 0 = Set.Ioo δ (1 / δ) :=
        Set.inter_eq_left.mpr (fun x hx => lt_trans hδ hx.1)
      rw [hsub]
    refine Filter.Tendsto.congr' hrew.symm ?_
    have hdom : Integrable (fun τ : ℝ => |eps0| * (‖ω‖ + 1) * |chi τ|)
        (volume.restrict (Set.Ioi 0)) :=
      (hchi.norm).const_mul (|eps0| * (‖ω‖ + 1))
    refine tendsto_integral_filter_of_dominated_convergence
      (fun τ : ℝ => |eps0| * (‖ω‖ + 1) * |chi τ|) ?_ ?_ hdom ?_
    · refine Filter.Eventually.of_forall fun δ => ?_
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
      have h1 : AEStronglyMeasurable (fun τ : ℝ => ((eps0 * chi τ : ℝ) : ℂ))
          (volume.restrict (Set.Ioi 0)) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hchi.aestronglyMeasurable.const_mul eps0)
      have h2 : Continuous (fun τ : ℝ => Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))) :=
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
      exact (h1.mul_const _).mul h2.aestronglyMeasurable
    · have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hIoo] with δ hδ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      by_cases hmem : τ ∈ Set.Ioo δ (1 / δ)
      · rw [Set.indicator_of_mem hmem]
        have him : (ω - Complex.I * (δ : ℂ)).im ≤ 0 := by
          simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
          linarith [hδ.1]
        have hnorm_w : ‖ω - Complex.I * (δ : ℂ)‖ ≤ ‖ω‖ + 1 := by
          calc ‖ω - Complex.I * (δ : ℂ)‖ ≤ ‖ω‖ + ‖Complex.I * (δ : ℂ)‖ := norm_sub_le _ _
            _ = ‖ω‖ + δ := by
                rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                    Real.norm_eq_abs, abs_of_pos hδ.1]
            _ ≤ ‖ω‖ + 1 := by linarith [hδ.2]
        calc ‖((eps0 * chi τ : ℝ) : ℂ) * (ω - Complex.I * δ) *
                Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))‖
            = |eps0| * |chi τ| * ‖ω - Complex.I * (δ : ℂ)‖ *
                ‖Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          _ ≤ |eps0| * |chi τ| * (‖ω‖ + 1) * 1 := by
              gcongr
              exact norm_exp_neg_I_mul_of_im_nonpos him hτ
          _ = |eps0| * (‖ω‖ + 1) * |chi τ| := by ring
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have hlim : Tendsto (fun δ : ℝ =>
            ((eps0 * chi τ : ℝ) : ℂ) * (ω - Complex.I * δ) *
              Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (((eps0 * chi τ : ℝ) : ℂ) * ω * Complex.exp (-(Complex.I * ω * τ)))) := by
        have hc : Continuous (fun δ : ℝ =>
            ((eps0 * chi τ : ℝ) : ℂ) * (ω - Complex.I * δ) *
              Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))) := by
          fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      have hpos : 0 < min τ (1 / τ) := lt_min hτ (one_div_pos.mpr hτ)
      filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
      have hmem : τ ∈ Set.Ioo δ (1 / δ) := by
        refine ⟨lt_of_lt_of_le hδ.2 (min_le_left _ _), ?_⟩
        rw [lt_one_div hτ hδ.1]
        exact lt_of_lt_of_le hδ.2 (min_le_right _ _)
      rw [Set.indicator_of_mem hmem]
  · exact differentiableOn_id.mul (differentiableOn_permDev eps0 chi hchi)
  · exact continuousOn_id.mul (continuousOn_permDev eps0 chi hchi)
