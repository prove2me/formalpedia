-- Prove2me | solution 1 for JRCurvedQFT.SharpTime.eq_4_11
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T05:43:35.852027+00:00
-- url     : https://prove2.me/submissions/7e08494b-7cd1-46e4-b82c-2f98a625f758

import Mathlib

open scoped Manifold ContDiff ENNReal Topology FourierTransform RealInnerProductSpace
open Bundle MeasureTheory

private lemma jr_integral_exp_Ioi (z : ℂ) (hz : z.re < 0) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (z * (x : ℂ)) = -1 / z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have h_int_norm : IntegrableOn (fun x : ℝ => Real.exp (z.re * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi hz 0
  have h_int : IntegrableOn (fun x : ℝ => Complex.exp (z * (x : ℂ))) (Set.Ioi 0) volume := by
    refine Integrable.mono' h_int_norm (by fun_prop) ?_
    filter_upwards with x
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) (Complex.exp (z * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) (z * 1) x :=
      (Complex.ofRealCLM.hasDerivAt).const_mul z
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ))) (Complex.exp (z * (x : ℂ)) * z) x := by
      simpa [mul_one] using h1.cexp
    simpa [mul_div_cancel_right₀ _ hz0] using h2.div_const z
  have htend : Filter.Tendsto (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ => Complex.exp (z * (t : ℂ))) Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Filter.Tendsto (fun t : ℝ => Real.exp (z.re * t)) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hz)
      refine hreal.congr fun t => ?_
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simpa [zero_div] using h0.div_const z
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h_int htend
  simpa [neg_div] using hFTC

private lemma jr_integral_exp_Iic (z : ℂ) (hz : 0 < z.re) :
    ∫ x in Set.Iic (0 : ℝ), Complex.exp (z * (x : ℂ)) = 1 / z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  have h_int_norm : IntegrableOn (fun x : ℝ => Real.exp (z.re * x)) (Set.Iic 0) volume :=
    integrableOn_exp_mul_Iic hz 0
  have h_int : IntegrableOn (fun x : ℝ => Complex.exp (z * (x : ℂ))) (Set.Iic 0) volume := by
    refine Integrable.mono' h_int_norm (by fun_prop) ?_
    filter_upwards with x
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hderiv : ∀ x ∈ Set.Iic (0 : ℝ),
      HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) (Complex.exp (z * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) (z * 1) x :=
      (Complex.ofRealCLM.hasDerivAt).const_mul z
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ))) (Complex.exp (z * (x : ℂ)) * z) x := by
      simpa [mul_one] using h1.cexp
    simpa [mul_div_cancel_right₀ _ hz0] using h2.div_const z
  have htend : Filter.Tendsto (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) Filter.atBot (𝓝 0) := by
    have h0 : Filter.Tendsto (fun t : ℝ => Complex.exp (z * (t : ℂ))) Filter.atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Filter.Tendsto (fun t : ℝ => Real.exp (z.re * t)) Filter.atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atBot hz)
      refine hreal.congr fun t => ?_
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simpa [zero_div] using h0.div_const z
  have hFTC := integral_Iic_of_hasDerivAt_of_tendsto' hderiv h_int htend
  simpa using hFTC

theorem solution (lam : ℝ) (hlam : 0 < lam) (τ : ℝ) :
    ∫ E : ℝ, Complex.exp (Complex.I * E * τ) / ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2)
      = (Real.pi * Real.exp (-(|τ| * lam)) / lam : ℝ) := by
  let f : ℝ → ℂ := fun x => ((Real.exp (-(|x| * lam)) : ℝ) : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hf_int_Ioi : IntegrableOn f (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-lam * x)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine Integrable.mono' h1 hf_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos hx]
    simp [mul_comm]
  have hf_int_Iic : IntegrableOn f (Set.Iic 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (lam * x)) (Set.Iic 0) volume :=
      integrableOn_exp_mul_Iic hlam 0
    refine Integrable.mono' h1 hf_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonpos hx]
    simp [mul_comm]
  have hf_int : Integrable f volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
    exact hf_int_Iic.union hf_int_Ioi
  have hFf : ∀ w : ℝ, 𝓕 f w =
      (2 * (lam : ℂ)) / ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2) := by
    intro w
    rw [Real.fourier_eq']
    let g : ℝ → ℂ := fun x => Complex.exp (↑(-2 * Real.pi * ⟪x, w⟫) * Complex.I) • f x
    have hg_cont : Continuous g := by fun_prop
    have hg_norm : ∀ x, ‖g x‖ = ‖f x‖ := fun x => by
      dsimp [g]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hg_int_Ioi : IntegrableOn g (Set.Ioi 0) volume :=
      Integrable.mono hf_int_Ioi hg_cont.aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun x => (hg_norm x).le)
    have hg_int_Iic : IntegrableOn g (Set.Iic 0) volume :=
      Integrable.mono hf_int_Iic hg_cont.aestronglyMeasurable.restrict
        (Filter.Eventually.of_forall fun x => (hg_norm x).le)
    have hsplit : ∫ x : ℝ, g x = (∫ x in Set.Iic 0, g x) + (∫ x in Set.Ioi 0, g x) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi]
      exact setIntegral_union (Set.Iic_disjoint_Ioi (le_rfl : (0 : ℝ) ≤ 0)) measurableSet_Ioi
        hg_int_Iic hg_int_Ioi
    let z₁ : ℂ := -((lam : ℂ) + (2 * (Real.pi : ℂ) * (w : ℂ)) * Complex.I)
    let z₂ : ℂ := (lam : ℂ) - (2 * (Real.pi : ℂ) * (w : ℂ)) * Complex.I
    have hz₁_re : z₁.re < 0 := by simp [z₁, hlam]
    have hz₂_re : 0 < z₂.re := by simp [z₂, hlam]
    have hIoi_eq : ∫ x in Set.Ioi (0 : ℝ), g x = ∫ x : ℝ in Set.Ioi (0 : ℝ), Complex.exp (z₁ * (x : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      dsimp [g, f, z₁]
      rw [Complex.ofReal_exp, abs_of_pos hx, ← Complex.exp_add]
      congr 1
      simp only [conj_trivial]
      push_cast
      ring
    have hIic_eq : ∫ x in Set.Iic (0 : ℝ), g x = ∫ x : ℝ in Set.Iic (0 : ℝ), Complex.exp (z₂ * (x : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
      dsimp [g, f, z₂]
      rw [Complex.ofReal_exp, abs_of_nonpos hx, ← Complex.exp_add]
      congr 1
      simp only [conj_trivial]
      push_cast
      ring
    change ∫ x : ℝ, g x = (2 * (lam : ℂ)) / ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2)
    rw [hsplit, hIoi_eq, hIic_eq, jr_integral_exp_Ioi z₁ hz₁_re, jr_integral_exp_Iic z₂ hz₂_re]
    have hz1_ne : (lam : ℂ) + (2 * (Real.pi : ℂ) * (w : ℂ)) * Complex.I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hz2_ne : (lam : ℂ) - (2 * (Real.pi : ℂ) * (w : ℂ)) * Complex.I ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hz1_ne' : z₁ ≠ 0 := neg_ne_zero.mpr hz1_ne
    have hdenom_ne : (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2 ≠ 0 := by
      have hreal : ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2).re =
          (2 * Real.pi * w) ^ 2 + lam ^ 2 := by
        norm_cast
      intro h
      rw [h, Complex.zero_re] at hreal
      nlinarith [sq_nonneg (2 * Real.pi * w)]
    rw [div_add_div _ _ hz2_ne hz1_ne', div_eq_div_iff (mul_ne_zero hz2_ne hz1_ne') hdenom_ne]
    dsimp [z₁, z₂]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hFf_int : Integrable (𝓕 f) volume := by
    have hfn : 𝓕 f = fun w : ℝ =>
        (2 * (lam : ℂ)) / ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2) := funext hFf
    rw [hfn]
    have hreal_int : Integrable (fun w : ℝ => (2 / lam) * (1 + ((2 * Real.pi / lam) * w) ^ 2)⁻¹) volume := by
      have hne : (2 * Real.pi / lam) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam.ne'
      exact (integrable_inv_one_add_sq.comp_mul_left' hne).const_mul (2 / lam)
    have hFf_cont : Continuous (fun w : ℝ =>
        (2 * (lam : ℂ)) / ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2)) := by
      refine Continuous.div continuous_const (by fun_prop) fun w => ?_
      have hreal : ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2).re =
          (2 * Real.pi * w) ^ 2 + lam ^ 2 := by norm_cast
      intro h
      rw [h, Complex.zero_re] at hreal
      nlinarith [sq_nonneg (2 * Real.pi * w)]
    refine Integrable.mono' hreal_int hFf_cont.aestronglyMeasurable ?_
    filter_upwards with w
    have hden_pos : 0 < (2 * Real.pi * w) ^ 2 + lam ^ 2 := by positivity
    have hnorm : ‖(2 * (lam : ℂ)) / ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2)‖ =
        (2 * lam) / ((2 * Real.pi * w) ^ 2 + lam ^ 2) := by
      have h1 : (2 * (lam : ℂ)) / ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2) =
          (((2 * lam) / ((2 * Real.pi * w) ^ 2 + lam ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hreal_eq : (2 / lam) * (1 + ((2 * Real.pi / lam) * w) ^ 2)⁻¹ =
        (2 * lam) / ((2 * Real.pi * w) ^ 2 + lam ^ 2) := by
      field_simp [hlam.ne', hden_pos.ne']
      ring
    linarith
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) τ
  rw [Real.fourierInv_eq'] at hinv
  have hinv2 : (∫ w : ℝ, Complex.exp (↑(2 * Real.pi * ⟪w, τ⟫) * Complex.I) •
      ((2 * (lam : ℂ)) / ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2))) = f τ := by
    simpa [hFf] using hinv
  have hscale := Measure.integral_comp_mul_left
    (fun E : ℝ => Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ)) *
      ((2 * (lam : ℂ)) / ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2))) (2 * Real.pi)
  have hscale2 : (∫ w : ℝ, Complex.exp (Complex.I * ↑(2 * Real.pi * w) * (τ : ℂ)) *
        ((2 * (lam : ℂ)) / (↑(2 * Real.pi * w) ^ 2 + (lam : ℂ) ^ 2))) =
      (|(2 * Real.pi)⁻¹| : ℝ) •
        ∫ E : ℝ, Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ)) *
          ((2 * (lam : ℂ)) / ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2)) := hscale
  have hmatch : (∫ w : ℝ, Complex.exp (↑(2 * Real.pi * ⟪w, τ⟫) * Complex.I) •
        ((2 * (lam : ℂ)) / ((2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 + (lam : ℂ) ^ 2))) =
      ∫ w : ℝ, Complex.exp (Complex.I * ↑(2 * Real.pi * w) * (τ : ℂ)) *
        ((2 * (lam : ℂ)) / (↑(2 * Real.pi * w) ^ 2 + (lam : ℂ) ^ 2)) := by
    congr 1; ext w
    simp only [smul_eq_mul]
    congr 2
    · simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    · push_cast; rfl
  rw [hmatch, hscale2] at hinv2
  have hconst_pull : ((|(2 * Real.pi)⁻¹| : ℝ) •
        ∫ E : ℝ, Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ)) *
          ((2 * (lam : ℂ)) / ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2))) =
      ((lam : ℂ) / (Real.pi : ℂ)) *
        ∫ E : ℝ, Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ)) / ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2) := by
    have hsmul : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ :=
      abs_of_pos (inv_pos.mpr (mul_pos two_pos Real.pi_pos))
    rw [hsmul, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    congr 1; ext E
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_inv]
    simp only [div_eq_mul_inv]
    rw [show (2 : ℂ)⁻¹ * (Real.pi : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ)) *
            (2 * (lam : ℂ) * ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2)⁻¹)) =
        ((2 : ℂ)⁻¹ * 2) * ((lam : ℂ) * (Real.pi : ℂ)⁻¹ *
          (Complex.exp (Complex.I * (E : ℂ) * (τ : ℂ)) * ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2)⁻¹)) by ring,
      inv_mul_cancel₀ two_ne_zero, one_mul]
  rw [hconst_pull] at hinv2
  have hcoeff_ne : ((lam : ℂ) / (Real.pi : ℂ)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdiv := congr_arg (fun z : ℂ => z / ((lam : ℂ) / (Real.pi : ℂ))) hinv2
  rw [mul_div_cancel_left₀ _ hcoeff_ne] at hdiv
  rw [hdiv]
  dsimp [f]
  push_cast
  rw [div_div_eq_mul_div]
  ring
