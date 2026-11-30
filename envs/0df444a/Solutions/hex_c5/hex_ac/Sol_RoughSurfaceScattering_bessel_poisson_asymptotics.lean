-- Prove2me | solution 1 for RoughSurfaceScattering.bessel_poisson_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T09:26:15.587892+00:00
-- url     : https://prove2.me/submissions/653af584-9800-4c93-bfd1-05b61d87662b

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_cc.hex_d9.Thm_RoughSurfaceScattering_log_gauss_integral

open MeasureTheory Filter Topology
open MeasureTheory Filter Topology Real



lemma norm_cexp_gauss (b : ℂ) (hb : 0 ≤ b.re) (s : ℝ) : ‖Complex.exp (-b * (s : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have : (-b * (s : ℂ) ^ 2).re = -(b.re * s ^ 2) := by
    rw [← Complex.ofReal_pow, neg_mul, Complex.neg_re, Complex.re_mul_ofReal]
  rw [this, Real.exp_le_one_iff]
  have := sq_nonneg s
  nlinarith

lemma integral_inv_sq (R T : ℝ) (hR : 0 < R) (hRT : R ≤ T) :
    ∫ s in R..T, (s ^ 2)⁻¹ = R⁻¹ - T⁻¹ := by
  have h : ∀ s ∈ Set.uIcc R T, HasDerivAt (fun s : ℝ => -s⁻¹) ((s ^ 2)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le hRT] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have := (hasDerivAt_inv hs0).neg
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · ring
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hRT]
    exact (continuousOn_pow 2).inv₀ fun s hs => pow_ne_zero 2 (by linarith [hs.1])

/-- uniform tail bound for Gaussian / Fresnel integrals -/
lemma gauss_tail (b : ℂ) (hb : 0 ≤ b.re) (hb0 : b ≠ 0) (R T : ℝ) (hR : 0 < R) (hRT : R ≤ T) :
    ‖∫ s in R..T, Complex.exp (-b * (s : ℂ) ^ 2)‖ ≤ 1 / (‖b‖ * R) := by
  have hpos : ∀ s ∈ Set.uIcc R T, 0 < s := fun s hs => by
    rw [Set.uIcc_of_le hRT] at hs; linarith [hs.1]
  set u : ℝ → ℂ := fun s => -1 / (2 * b * s)
  set u' : ℝ → ℂ := fun s => 1 / (2 * b * (s : ℂ) ^ 2)
  set v : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ) ^ 2)
  set v' : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ) ^ 2) * (-2 * b * s)
  have hu : ∀ s ∈ Set.uIcc R T, HasDerivAt u (u' s) s := by
    intro s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (hpos s hs).ne'
    have h1 : HasDerivAt (fun s : ℝ => 2 * b * (s : ℂ)) (2 * b) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (2 * b)
    have h2 := (hasDerivAt_const s (-1 : ℂ)).div h1 (mul_ne_zero (mul_ne_zero two_ne_zero hb0) hs0)
    refine h2.congr_deriv ?_
    simp only [u']
    field_simp
    ring
  have hv : ∀ s ∈ Set.uIcc R T, HasDerivAt v (v' s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -b * (s : ℂ) ^ 2) (-b * (2 * (s : ℂ))) s := by
      have := (((hasDerivAt_id s).ofReal_comp).pow 2).const_mul (-b)
      simpa using this
    exact h1.cexp.congr_deriv (by simp only [v']; ring)
  have hu'i : IntervalIntegrable u' volume R T := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun s hs => ?_
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (hpos s hs).ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero hb0) (pow_ne_zero 2 hs0)
  have hv'i : IntervalIntegrable v' volume R T := Continuous.intervalIntegrable (by fun_prop) _ _
  have heq : ∫ s in R..T, Complex.exp (-b * (s : ℂ) ^ 2) = ∫ s in R..T, u s * v' s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (hpos s hs).ne'
    simp only [u, v']
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i]
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hT : 0 < T := by linarith
  have hu_n : ∀ s : ℝ, 0 < s → ‖u s‖ = 1 / (2 * ‖b‖ * s) := by
    intro s hs
    simp only [u, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    norm_num
  have hu'_n : ∀ s : ℝ, 0 < s → ‖u' s‖ = (2 * ‖b‖)⁻¹ * (s ^ 2)⁻¹ := by
    intro s hs
    simp only [u', norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    norm_num
    ring
  have e1 : ‖u T * v T‖ ≤ 1 / (2 * ‖b‖ * T) := by
    rw [norm_mul, hu_n T hT]
    exact mul_le_of_le_one_right (by positivity) (norm_cexp_gauss b hb T)
  have e2 : ‖u R * v R‖ ≤ 1 / (2 * ‖b‖ * R) := by
    rw [norm_mul, hu_n R hR]
    exact mul_le_of_le_one_right (by positivity) (norm_cexp_gauss b hb R)
  have e3 : ‖∫ s in R..T, u' s * v s‖ ≤ (2 * ‖b‖)⁻¹ * (R⁻¹ - T⁻¹) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hRT).trans ?_
    rw [← integral_inv_sq R T hR hRT, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hRT ?_ ?_ fun s hs => ?_
    · exact (hu'i.mul_continuousOn (by fun_prop)).norm
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hRT]
      exact continuousOn_const.mul ((continuousOn_pow 2).inv₀ fun s hs =>
        pow_ne_zero 2 (by linarith [hs.1]))
    · have hs0 : 0 < s := by linarith [hs.1]
      rw [norm_mul, hu'_n s hs0]
      exact mul_le_of_le_one_right (by positivity) (norm_cexp_gauss b hb s)
  calc ‖u T * v T - u R * v R - ∫ s in R..T, u' s * v s‖
      ≤ ‖u T * v T‖ + ‖u R * v R‖ + ‖∫ s in R..T, u' s * v s‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 1 / (2 * ‖b‖ * T) + 1 / (2 * ‖b‖ * R) + (2 * ‖b‖)⁻¹ * (R⁻¹ - T⁻¹) := by gcongr
    _ = 1 / (‖b‖ * R) := by field_simp; ring

lemma gauss_window (b : ℂ) (hb : 0 < b.re) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ‖(∫ s in (-A)..B, Complex.exp (-b * (s : ℂ) ^ 2)) - (Real.pi / b) ^ (1 / 2 : ℂ)‖ ≤
      1 / (‖b‖ * A) + 1 / (‖b‖ * B) := by
  have hb0 : b ≠ 0 := fun h => by rw [h, Complex.zero_re] at hb; exact lt_irrefl 0 hb
  set f : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ) ^ 2)
  have hfi : Integrable f := integrable_cexp_neg_mul_sq hb
  have hlim : Tendsto (fun T : ℝ => ∫ s in (-T)..T, f s) atTop (𝓝 (∫ s, f s)) :=
    intervalIntegral_tendsto_integral hfi tendsto_neg_atTop_atBot tendsto_id
  rw [← integral_gaussian_complex hb]
  have hint : ∀ p q : ℝ, IntervalIntegrable f volume p q :=
    fun p q => Continuous.intervalIntegrable (by fun_prop) p q
  have hsym : ∀ T : ℝ, ∫ s in (-T)..(-A), f s = ∫ s in A..T, f s := by
    intro T
    have := intervalIntegral.integral_comp_neg (a := A) (b := T) f
    rw [← this]
    simp only [f, Complex.ofReal_neg, neg_sq]
  have hbd : ∀ᶠ T in atTop, ‖(∫ s in (-A)..B, f s) - ∫ s in (-T)..T, f s‖ ≤
      1 / (‖b‖ * A) + 1 / (‖b‖ * B) := by
    filter_upwards [eventually_ge_atTop (max A B)] with T hT
    have hAT : A ≤ T := (le_max_left _ _).trans hT
    have hBT : B ≤ T := (le_max_right _ _).trans hT
    have hsplit : ∫ s in (-T)..T, f s =
        (∫ s in (-T)..(-A), f s) + (∫ s in (-A)..B, f s) + ∫ s in B..T, f s := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    rw [hsplit, hsym T]
    have e : (∫ s in (-A)..B, f s) -
        ((∫ s in A..T, f s) + (∫ s in (-A)..B, f s) + ∫ s in B..T, f s) =
        -((∫ s in A..T, f s) + ∫ s in B..T, f s) := by ring
    rw [e, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (gauss_tail b hb.le hb0 A T hA hAT)
      (gauss_tail b hb.le hb0 B T hB hBT))
  exact le_of_tendsto ((tendsto_const_nhds.sub hlim).norm) hbd

theorem fresnel_bound (lam : ℝ) (hlam : 0 < lam) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ‖(∫ s in (-A)..B, Complex.exp (-(Complex.I * lam) * (s : ℂ) ^ 2)) -
      (Real.sqrt (Real.pi / lam) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤
      1 / (lam * A) + 1 / (lam * B) := by
  set b : ℝ → ℂ := fun ε => (ε : ℂ) + Complex.I * lam
  have hbn : ∀ ε : ℝ, lam ≤ ‖b ε‖ := fun ε => by
    have := Complex.abs_im_le_norm (b ε)
    simp only [b, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.ofReal_im,
      add_zero] at this
    rwa [abs_of_pos hlam] at this
  have hb0 : ∀ ε : ℝ, b ε ≠ 0 := fun ε h => by
    have := hbn ε; rw [h, norm_zero] at this; linarith
  set F : ℝ → ℂ := fun ε =>
    (∫ s in (-A)..B, Complex.exp (-b ε * (s : ℂ) ^ 2)) - (Real.pi / b ε) ^ (1 / 2 : ℂ)
  have hFb : ∀ ε : ℝ, 0 < ε → ‖F ε‖ ≤ 1 / (lam * A) + 1 / (lam * B) := by
    intro ε hε
    have hre : 0 < (b ε).re := by simp [b, hε]
    refine (gauss_window (b ε) hre A B hA hB).trans ?_
    have h1 : 1 / (‖b ε‖ * A) ≤ 1 / (lam * A) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (hbn ε) hA.le)
    have h2 : 1 / (‖b ε‖ * B) ≤ 1 / (lam * B) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (hbn ε) hB.le)
    linarith
  -- continuity of `F` at `0`
  have hslit : (Real.pi : ℂ) / b 0 ∈ Complex.slitPlane := by
    have e : (Real.pi : ℂ) / b 0 = ((Real.pi / lam : ℝ) : ℂ) * (-Complex.I) := by
      simp only [b, Complex.ofReal_zero, zero_add]
      have : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero this)]
      push_cast
      rw [show (Real.pi : ℂ) / lam * -Complex.I * (Complex.I * lam) =
        Real.pi * (lam / lam) * (-(Complex.I * Complex.I)) by ring, div_self this, Complex.I_mul_I]
      ring
    rw [e, Complex.mem_slitPlane_iff]
    right
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.I_im,
      Complex.neg_re, Complex.I_re, zero_mul, add_zero, neg_zero]
    have : 0 < Real.pi / lam := by positivity
    linarith
  have hFc : ContinuousAt F 0 := by
    have h1 : Continuous fun ε : ℝ => ∫ s in (-A)..B, Complex.exp (-b ε * (s : ℂ) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by simp only [b]; fun_prop) _ _
    have h2 : ContinuousAt (fun ε : ℝ => (Real.pi : ℂ) / b ε) 0 :=
      (continuous_const.continuousAt).div (by simp only [b]; fun_prop) (hb0 0)
    exact h1.continuousAt.sub ((continuousAt_cpow_const (b := (1 / 2 : ℂ)) hslit).comp (f := fun ε : ℝ => (Real.pi : ℂ) / b ε) h2)
  have hF0 : ‖F 0‖ ≤ 1 / (lam * A) + 1 / (lam * B) := by
    have ht : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := hFc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht.norm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hFb ε hε
  -- the value at `0`
  have hval : (Real.pi / b 0) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / lam) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)) := by
    have e : (Real.pi : ℂ) / b 0 = ((Real.pi / lam : ℝ) : ℂ) * (-Complex.I) := by
      simp only [b, Complex.ofReal_zero, zero_add]
      have : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
      rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero this)]
      push_cast
      rw [show (Real.pi : ℂ) / lam * -Complex.I * (Complex.I * lam) =
        Real.pi * (lam / lam) * (-(Complex.I * Complex.I)) by ring, div_self this, Complex.I_mul_I]
      ring
    have hr : 0 < Real.pi / lam := by positivity
    rw [e, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne')
      (neg_ne_zero.mpr Complex.I_ne_zero)), Complex.log_ofReal_mul hr
      (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have : F 0 = (∫ s in (-A)..B, Complex.exp (-(Complex.I * lam) * (s : ℂ) ^ 2)) -
      (Real.sqrt (Real.pi / lam) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)) := by
    simp only [F, hval]
    simp [b]
  rw [← this]
  exact hF0


/-- integration by parts away from the stationary point `0` -/
lemma quad_outer (μ x : ℝ) (hμ : 0 < μ) (hx : 0 < x) (w w' : ℝ → ℝ) (p q L M : ℝ) (hpq : p ≤ q)
    (h0 : ∀ s ∈ Set.Icc p q, s ≠ 0)
    (hw : ∀ s ∈ Set.Icc p q, HasDerivAt w (w' s) s)
    (hw'c : ContinuousOn w' (Set.Icc p q)) (hwc : ContinuousOn w (Set.Icc p q))
    (hL : ∀ s ∈ Set.Icc p q, |w s| ≤ L * |s|)
    (hM : ∀ s ∈ Set.Icc p q, |w' s * s - w s| ≤ M * s ^ 2) :
    ‖∫ s in p..q, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ)‖ ≤
      (2 * L + M * (q - p)) / (2 * μ * x) := by
  have hk : (-2 * Complex.I * (μ * x : ℂ)) ≠ 0 := by
    have : (μ * x : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hμ hx).ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) this
  set K : ℂ := -2 * Complex.I * (μ * x : ℂ)
  have hKn : ‖K‖ = 2 * μ * x := by
    simp only [K, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ,
      abs_of_pos hx]
    ring
  set u : ℝ → ℂ := fun s => ((w s / s : ℝ) : ℂ) / K
  set u' : ℝ → ℂ := fun s => (((w' s * s - w s) / s ^ 2 : ℝ) : ℂ) / K
  set v : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2)
  set v' : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (K * s)
  have hu : ∀ s ∈ Set.uIcc p q, HasDerivAt u (u' s) s := by
    intro s hs
    rw [Set.uIcc_of_le hpq] at hs
    have := (((hw s hs).div (hasDerivAt_id s) (h0 s hs)).ofReal_comp).div_const K
    refine this.congr_deriv ?_
    simp only [u', id]
    congr 2
    field_simp
  have hv : ∀ s ∈ Set.uIcc p q, HasDerivAt v (v' s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(Complex.I * (μ * x)) * (s : ℂ) ^ 2)
        (-(Complex.I * (μ * x)) * (2 * (s : ℂ))) s := by
      have := (((hasDerivAt_id s).ofReal_comp).pow 2).const_mul (-(Complex.I * (μ * x : ℂ)))
      simpa using this
    exact h1.cexp.congr_deriv (by simp only [v', K]; ring)
  have hu'i : IntervalIntegrable u' volume p q := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpq]
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).div_const K
    exact ((hw'c.mul continuousOn_id).sub hwc).div (continuousOn_id.pow 2)
      (fun s hs => pow_ne_zero 2 (h0 s hs))
  have hv'i : IntervalIntegrable v' volume p q := Continuous.intervalIntegrable (by fun_prop) _ _
  have heq : ∫ s in p..q, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ) =
      ∫ s in p..q, u s * v' s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hpq] at hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast h0 s hs
    simp only [u, v']
    push_cast
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i]
  have hvn : ∀ s : ℝ, ‖v s‖ = 1 := by
    intro s
    simp only [v]
    rw [show -(Complex.I * ((μ : ℂ) * (x : ℂ))) * (s : ℂ) ^ 2 = ((-(μ * x * s ^ 2)) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hun : ∀ s ∈ Set.Icc p q, ‖u s‖ ≤ L / (2 * μ * x) := by
    intro s hs
    simp only [u, norm_div, hKn, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    have hs := abs_pos.mpr (h0 s hs)
    rw [div_le_iff₀ hs]
    exact hL s ‹_›
  have hu'n : ∀ s ∈ Set.Icc p q, ‖u' s‖ ≤ M / (2 * μ * x) := by
    intro s hs
    simp only [u', norm_div, hKn, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    have hs2 : 0 < s ^ 2 := by have := h0 s hs; positivity
    rw [abs_of_pos hs2, div_le_iff₀ hs2]
    exact hM s hs
  have hpI : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
  have hqI : q ∈ Set.Icc p q := ⟨hpq, le_rfl⟩
  have hI : ‖∫ s in p..q, u' s * v s‖ ≤ M / (2 * μ * x) * |q - p| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le hpq] at hs
    rw [norm_mul, hvn, mul_one]
    exact hu'n s ⟨hs.1.le, hs.2⟩
  calc ‖u q * v q - u p * v p - ∫ s in p..q, u' s * v s‖
      ≤ ‖u q * v q‖ + ‖u p * v p‖ + ‖∫ s in p..q, u' s * v s‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ L / (2 * μ * x) + L / (2 * μ * x) + M / (2 * μ * x) * |q - p| := by
        rw [norm_mul, norm_mul, hvn, hvn, mul_one, mul_one]
        exact add_le_add (add_le_add (hun q hqI) (hun p hpI)) hI
    _ = (2 * L + M * (q - p)) / (2 * μ * x) := by
        rw [abs_of_nonneg (by linarith)]; field_simp; ring

theorem qpa (μ : ℝ) (hμ : 0 < μ) (σ1 σ2 η : ℝ) (h1 : 0 < σ1) (h2 : 0 < σ2)
    (hη : 0 < η) (G : ℝ → ℝ) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.Ioo (-σ1 - η) (σ2 + η))) :
    Filter.Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
        (∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)))
      Filter.atTop (nhds 0) := by
  set U := Set.Ioo (-σ1 - η) (σ2 + η) with hUdef
  set I := Set.Icc (-σ1) σ2 with hIdef
  have hUo : IsOpen U := isOpen_Ioo
  have hIU : I ⊆ U := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hG1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv G) U := hG.deriv_of_isOpen hUo (by simp)
  have hG2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv G)) U := hG1.deriv_of_isOpen hUo (by simp)
  have hdG : ∀ s ∈ U, HasDerivAt G (deriv G s) s := fun s hs =>
    ((hG.differentiableOn (by simp)) s hs).differentiableAt (hUo.mem_nhds hs) |>.hasDerivAt
  have hdG1 : ∀ s ∈ U, HasDerivAt (deriv G) (deriv (deriv G) s) s := fun s hs =>
    ((hG1.differentiableOn (by simp)) s hs).differentiableAt (hUo.mem_nhds hs) |>.hasDerivAt
  obtain ⟨L0, hL0⟩ := (isCompact_Icc (a := -σ1) (b := σ2)).exists_bound_of_continuousOn
    (hG1.continuousOn.mono hIU)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -σ1) (b := σ2)).exists_bound_of_continuousOn
    (hG2.continuousOn.mono hIU)
  set L := max L0 0
  set M := max M0 0
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  set w : ℝ → ℝ := fun s => G s - G 0
  -- first-order Taylor
  have hL : ∀ s ∈ I, |w s| ≤ L * |s| := by
    intro s hs
    have := (convex_Icc (-σ1) σ2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := deriv G) (C := L)
      (fun r hr => (hdG r (hIU hr)).hasDerivWithinAt)
      (fun r hr => (hL0 r hr).trans (le_max_left _ _)) h0I hs
    simpa [w, Real.norm_eq_abs] using this
  -- second-order Taylor
  have hM : ∀ s ∈ I, |deriv G s * s - w s| ≤ M * s ^ 2 := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ I := Set.uIcc_subset_Icc h0I hs
    set k : ℝ → ℝ := fun r => deriv G r * r - (G r - G 0)
    have hk : ∀ r ∈ Set.uIcc 0 s, HasDerivWithinAt k (deriv (deriv G) r * r) (Set.uIcc 0 s) r := by
      intro r hr
      have h := ((hdG1 r (hIU (hsub hr))).mul (hasDerivAt_id r)).sub
        ((hdG r (hIU (hsub hr))).sub_const (G 0))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp only [id]; ring
    have hb : ∀ r ∈ Set.uIcc 0 s, ‖deriv (deriv G) r * r‖ ≤ M * |s| := by
      intro r hr
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hr' : |r| ≤ |s| := by
        rcases le_total 0 s with h | h
        · rw [Set.uIcc_of_le h] at hr; rw [abs_of_nonneg hr.1, abs_of_nonneg h]; exact hr.2
        · rw [Set.uIcc_of_ge h] at hr
          rw [abs_of_nonpos hr.2, abs_of_nonpos h]; linarith [hr.1]
      exact mul_le_mul ((hM0 r (hsub hr)).trans (le_max_left _ _)) hr' (abs_nonneg _)
        (le_max_right _ _)
    have := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hk hb
      Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [k, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at this
    simpa [w, sq_abs, pow_two, mul_assoc] using this
  -- bound for the `w` part
  set C1 : ℝ := (2 * L + M * (σ1 + σ2)) / μ
  have hw_cont : ContinuousOn w I := (hG.continuousOn.mono hIU).sub continuousOn_const
  have hw_der : ∀ s ∈ I, HasDerivAt w (deriv G s) s := fun s hs => (hdG s (hIU hs)).sub_const _
  have hI1 : ∀ x : ℝ, 0 < x →
      ‖∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ)‖ ≤
        C1 / x := by
    intro x hx
    set f : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ)
    have hfi : ∀ p q, p ∈ I → q ∈ I → IntervalIntegrable f volume p q := by
      intro p q hp hq
      refine ContinuousOn.intervalIntegrable ?_
      have hsub : Set.uIcc p q ⊆ I := Set.uIcc_subset_Icc hp hq
      exact ((by fun_prop : Continuous fun s : ℝ =>
        Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2)).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn (hw_cont.mono hsub))
    have hbd : ∀ ε : ℝ, 0 < ε → ε < min σ1 σ2 → ‖∫ s in (-σ1)..σ2, f s‖ ≤ 2 * L * ε ^ 2 + C1 / x := by
      intro ε hε hεm
      have hε1 : ε < σ1 := lt_of_lt_of_le hεm (min_le_left _ _)
      have hε2 : ε < σ2 := lt_of_lt_of_le hεm (min_le_right _ _)
      have m1 : -ε ∈ I := ⟨by linarith, by linarith⟩
      have m2 : ε ∈ I := ⟨by linarith, by linarith⟩
      have mA : -σ1 ∈ I := ⟨le_rfl, by linarith⟩
      have mB : σ2 ∈ I := ⟨by linarith, le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hfi _ _ mA m1) (hfi _ _ m1 mB),
        ← intervalIntegral.integral_add_adjacent_intervals (hfi _ _ m1 m2) (hfi _ _ m2 mB)]
      have hsubA : Set.Icc (-σ1) (-ε) ⊆ I := Set.Icc_subset_Icc le_rfl (by linarith)
      have hsubB : Set.Icc ε σ2 ⊆ I := Set.Icc_subset_Icc (by linarith) le_rfl
      have o1 := quad_outer μ x hμ hx w (deriv G) (-σ1) (-ε) L M (by linarith)
        (fun s hs => by linarith [hs.2]) (fun s hs => hw_der s (hsubA hs))
        (hG1.continuousOn.mono (hsubA.trans hIU)) (hw_cont.mono hsubA)
        (fun s hs => hL s (hsubA hs)) (fun s hs => hM s (hsubA hs))
      have o3 := quad_outer μ x hμ hx w (deriv G) ε σ2 L M (by linarith)
        (fun s hs => by linarith [hs.1]) (fun s hs => hw_der s (hsubB hs))
        (hG1.continuousOn.mono (hsubB.trans hIU)) (hw_cont.mono hsubB)
        (fun s hs => hL s (hsubB hs)) (fun s hs => hM s (hsubB hs))
      have o2 : ‖∫ s in (-ε)..ε, f s‖ ≤ L * ε * |ε - -ε| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hsI : s ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simp only [f, norm_mul]
        rw [show -(Complex.I * ((μ : ℂ) * (x : ℂ))) * (s : ℂ) ^ 2 = ((-(μ * x * s ^ 2)) : ℝ) *
          Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        refine (hL s hsI).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hM0' : 0 ≤ M := le_max_right _ _
      have hL0' : 0 ≤ L := le_max_right _ _
      have e1 : (2 * L + M * (-ε - -σ1)) / (2 * μ * x) ≤ C1 / (2 * x) := by
        rw [show C1 / (2 * x) = (2 * L + M * (σ1 + σ2)) / (2 * μ * x) by simp only [C1]; field_simp]
        gcongr; linarith
      have e3 : (2 * L + M * (σ2 - ε)) / (2 * μ * x) ≤ C1 / (2 * x) := by
        rw [show C1 / (2 * x) = (2 * L + M * (σ1 + σ2)) / (2 * μ * x) by simp only [C1]; field_simp]
        gcongr; linarith
      have hab : |ε - -ε| = 2 * ε := by rw [abs_of_pos (by linarith)]; ring
      rw [hab] at o2
      calc ‖(∫ s in (-σ1)..(-ε), f s) + ((∫ s in (-ε)..ε, f s) + ∫ s in ε..σ2, f s)‖
          ≤ ‖∫ s in (-σ1)..(-ε), f s‖ + (‖∫ s in (-ε)..ε, f s‖ + ‖∫ s in ε..σ2, f s‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ C1 / (2 * x) + (L * ε * (2 * ε) + C1 / (2 * x)) :=
            add_le_add (o1.trans e1) (add_le_add o2 (o3.trans e3))
        _ = 2 * L * ε ^ 2 + C1 / x := by field_simp; ring
    have hlim : Tendsto (fun ε : ℝ => 2 * L * ε ^ 2 + C1 / x) (𝓝[>] 0) (𝓝 (C1 / x)) := by
      have : Tendsto (fun ε : ℝ => 2 * L * ε ^ 2 + C1 / x) (𝓝 0) (𝓝 (2 * L * 0 ^ 2 + C1 / x)) :=
        ((continuous_const.mul (continuous_pow 2)).add continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min h1 h2)] with ε hε using hbd ε hε.1 hε.2
  set L0' : ℂ := (Real.sqrt (Real.pi / μ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))
  set K : ℝ := |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) + C1
  have hmain : ∀ x : ℝ, 0 < x → ‖(Real.sqrt x : ℂ) *
      (∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
      ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤
      K / Real.sqrt x := by
    intro x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    set e : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2)
    have hec : Continuous e := by fun_prop
    -- the Fresnel part
    have hsub : (Real.sqrt x : ℂ) * ∫ s in (-σ1)..σ2, e s =
        ∫ u in (-(σ1 * Real.sqrt x))..(σ2 * Real.sqrt x),
          Complex.exp (-(Complex.I * μ) * (u : ℂ) ^ 2) := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => Complex.exp (-(Complex.I * μ) * (u : ℂ) ^ 2)) (c := Real.sqrt x) hs.ne'
        (a := -σ1) (b := σ2)
      have hcongr : ∫ s in (-σ1)..σ2, e s =
          ∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * μ) * ((Real.sqrt x * s : ℝ) : ℂ) ^ 2) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [e]
        congr 1
        push_cast
        have : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = x := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
        rw [mul_pow, this]
        ring
      rw [hcongr, h, Complex.real_smul]
      have hsc : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [show Real.sqrt x * -σ1 = -(σ1 * Real.sqrt x) by ring,
        show Real.sqrt x * σ2 = σ2 * Real.sqrt x by ring]
      push_cast
      field_simp
    have hfr := fresnel_bound μ hμ (σ1 * Real.sqrt x) (σ2 * Real.sqrt x) (by positivity)
      (by positivity)
    rw [← hsub] at hfr
    -- splitting `G = G 0 + w`
    have hsplit : ∫ s in (-σ1)..σ2, e s * (G s : ℂ) =
        (G 0 : ℂ) * (∫ s in (-σ1)..σ2, e s) + ∫ s in (-σ1)..σ2, e s * (w s : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [w]; push_cast; ring
      · exact (hec.const_mul _).intervalIntegrable _ _
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact hec.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hw_cont)
    have hId := hI1 x hx
    have e1 : (Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)) =
        (G 0 : ℂ) * ((Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s) - L0') +
          (Real.sqrt x : ℂ) * ∫ s in (-σ1)..σ2, e s * (w s : ℂ) := by
      rw [hsplit]; simp only [L0']; push_cast; ring
    show ‖(Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤ _
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hs]
    have b1 : |G 0| * ‖(Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s) - L0'‖ ≤
        |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) / Real.sqrt x := by
      refine (mul_le_mul_of_nonneg_left hfr (abs_nonneg _)).trans (le_of_eq ?_)
      field_simp
    have b2 : Real.sqrt x * ‖∫ s in (-σ1)..σ2, e s * (w s : ℂ)‖ ≤ C1 / Real.sqrt x := by
      refine (mul_le_mul_of_nonneg_left hId hs.le).trans (le_of_eq ?_)
      field_simp
      linear_combination C1 * hss
    calc _ ≤ |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) / Real.sqrt x + C1 / Real.sqrt x :=
          add_le_add b1 b2
      _ = K / Real.sqrt x := by simp only [K]; ring
  have hlim : Tendsto (fun x : ℝ => K / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with x hx using hmain x hx


theorem qpa_rate (μ : ℝ) (hμ : 0 < μ) (σ1 σ2 η : ℝ) (h1 : 0 < σ1) (h2 : 0 < σ2)
    (hη : 0 < η) (G : ℝ → ℝ) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.Ioo (-σ1 - η) (σ2 + η))) :
    ∃ K : ℝ, ∀ x : ℝ, 0 < x → ‖(Real.sqrt x : ℂ) *
        (∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤
        K / Real.sqrt x := by
  set U := Set.Ioo (-σ1 - η) (σ2 + η) with hUdef
  set I := Set.Icc (-σ1) σ2 with hIdef
  have hUo : IsOpen U := isOpen_Ioo
  have hIU : I ⊆ U := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hG1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv G) U := hG.deriv_of_isOpen hUo (by simp)
  have hG2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv G)) U := hG1.deriv_of_isOpen hUo (by simp)
  have hdG : ∀ s ∈ U, HasDerivAt G (deriv G s) s := fun s hs =>
    ((hG.differentiableOn (by simp)) s hs).differentiableAt (hUo.mem_nhds hs) |>.hasDerivAt
  have hdG1 : ∀ s ∈ U, HasDerivAt (deriv G) (deriv (deriv G) s) s := fun s hs =>
    ((hG1.differentiableOn (by simp)) s hs).differentiableAt (hUo.mem_nhds hs) |>.hasDerivAt
  obtain ⟨L0, hL0⟩ := (isCompact_Icc (a := -σ1) (b := σ2)).exists_bound_of_continuousOn
    (hG1.continuousOn.mono hIU)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -σ1) (b := σ2)).exists_bound_of_continuousOn
    (hG2.continuousOn.mono hIU)
  set L := max L0 0
  set M := max M0 0
  have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  set w : ℝ → ℝ := fun s => G s - G 0
  -- first-order Taylor
  have hL : ∀ s ∈ I, |w s| ≤ L * |s| := by
    intro s hs
    have := (convex_Icc (-σ1) σ2).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := G) (f' := deriv G) (C := L)
      (fun r hr => (hdG r (hIU hr)).hasDerivWithinAt)
      (fun r hr => (hL0 r hr).trans (le_max_left _ _)) h0I hs
    simpa [w, Real.norm_eq_abs] using this
  -- second-order Taylor
  have hM : ∀ s ∈ I, |deriv G s * s - w s| ≤ M * s ^ 2 := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ I := Set.uIcc_subset_Icc h0I hs
    set k : ℝ → ℝ := fun r => deriv G r * r - (G r - G 0)
    have hk : ∀ r ∈ Set.uIcc 0 s, HasDerivWithinAt k (deriv (deriv G) r * r) (Set.uIcc 0 s) r := by
      intro r hr
      have h := ((hdG1 r (hIU (hsub hr))).mul (hasDerivAt_id r)).sub
        ((hdG r (hIU (hsub hr))).sub_const (G 0))
      refine (h.congr_deriv ?_).hasDerivWithinAt
      simp only [id]; ring
    have hb : ∀ r ∈ Set.uIcc 0 s, ‖deriv (deriv G) r * r‖ ≤ M * |s| := by
      intro r hr
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hr' : |r| ≤ |s| := by
        rcases le_total 0 s with h | h
        · rw [Set.uIcc_of_le h] at hr; rw [abs_of_nonneg hr.1, abs_of_nonneg h]; exact hr.2
        · rw [Set.uIcc_of_ge h] at hr
          rw [abs_of_nonpos hr.2, abs_of_nonpos h]; linarith [hr.1]
      exact mul_le_mul ((hM0 r (hsub hr)).trans (le_max_left _ _)) hr' (abs_nonneg _)
        (le_max_right _ _)
    have := (convex_uIcc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le hk hb
      Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [k, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at this
    simpa [w, sq_abs, pow_two, mul_assoc] using this
  -- bound for the `w` part
  set C1 : ℝ := (2 * L + M * (σ1 + σ2)) / μ
  have hw_cont : ContinuousOn w I := (hG.continuousOn.mono hIU).sub continuousOn_const
  have hw_der : ∀ s ∈ I, HasDerivAt w (deriv G s) s := fun s hs => (hdG s (hIU hs)).sub_const _
  have hI1 : ∀ x : ℝ, 0 < x →
      ‖∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ)‖ ≤
        C1 / x := by
    intro x hx
    set f : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (w s : ℂ)
    have hfi : ∀ p q, p ∈ I → q ∈ I → IntervalIntegrable f volume p q := by
      intro p q hp hq
      refine ContinuousOn.intervalIntegrable ?_
      have hsub : Set.uIcc p q ⊆ I := Set.uIcc_subset_Icc hp hq
      exact ((by fun_prop : Continuous fun s : ℝ =>
        Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2)).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn (hw_cont.mono hsub))
    have hbd : ∀ ε : ℝ, 0 < ε → ε < min σ1 σ2 → ‖∫ s in (-σ1)..σ2, f s‖ ≤ 2 * L * ε ^ 2 + C1 / x := by
      intro ε hε hεm
      have hε1 : ε < σ1 := lt_of_lt_of_le hεm (min_le_left _ _)
      have hε2 : ε < σ2 := lt_of_lt_of_le hεm (min_le_right _ _)
      have m1 : -ε ∈ I := ⟨by linarith, by linarith⟩
      have m2 : ε ∈ I := ⟨by linarith, by linarith⟩
      have mA : -σ1 ∈ I := ⟨le_rfl, by linarith⟩
      have mB : σ2 ∈ I := ⟨by linarith, le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hfi _ _ mA m1) (hfi _ _ m1 mB),
        ← intervalIntegral.integral_add_adjacent_intervals (hfi _ _ m1 m2) (hfi _ _ m2 mB)]
      have hsubA : Set.Icc (-σ1) (-ε) ⊆ I := Set.Icc_subset_Icc le_rfl (by linarith)
      have hsubB : Set.Icc ε σ2 ⊆ I := Set.Icc_subset_Icc (by linarith) le_rfl
      have o1 := quad_outer μ x hμ hx w (deriv G) (-σ1) (-ε) L M (by linarith)
        (fun s hs => by linarith [hs.2]) (fun s hs => hw_der s (hsubA hs))
        (hG1.continuousOn.mono (hsubA.trans hIU)) (hw_cont.mono hsubA)
        (fun s hs => hL s (hsubA hs)) (fun s hs => hM s (hsubA hs))
      have o3 := quad_outer μ x hμ hx w (deriv G) ε σ2 L M (by linarith)
        (fun s hs => by linarith [hs.1]) (fun s hs => hw_der s (hsubB hs))
        (hG1.continuousOn.mono (hsubB.trans hIU)) (hw_cont.mono hsubB)
        (fun s hs => hL s (hsubB hs)) (fun s hs => hM s (hsubB hs))
      have o2 : ‖∫ s in (-ε)..ε, f s‖ ≤ L * ε * |ε - -ε| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hsI : s ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simp only [f, norm_mul]
        rw [show -(Complex.I * ((μ : ℂ) * (x : ℂ))) * (s : ℂ) ^ 2 = ((-(μ * x * s ^ 2)) : ℝ) *
          Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        refine (hL s hsI).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have hM0' : 0 ≤ M := le_max_right _ _
      have hL0' : 0 ≤ L := le_max_right _ _
      have e1 : (2 * L + M * (-ε - -σ1)) / (2 * μ * x) ≤ C1 / (2 * x) := by
        rw [show C1 / (2 * x) = (2 * L + M * (σ1 + σ2)) / (2 * μ * x) by simp only [C1]; field_simp]
        gcongr; linarith
      have e3 : (2 * L + M * (σ2 - ε)) / (2 * μ * x) ≤ C1 / (2 * x) := by
        rw [show C1 / (2 * x) = (2 * L + M * (σ1 + σ2)) / (2 * μ * x) by simp only [C1]; field_simp]
        gcongr; linarith
      have hab : |ε - -ε| = 2 * ε := by rw [abs_of_pos (by linarith)]; ring
      rw [hab] at o2
      calc ‖(∫ s in (-σ1)..(-ε), f s) + ((∫ s in (-ε)..ε, f s) + ∫ s in ε..σ2, f s)‖
          ≤ ‖∫ s in (-σ1)..(-ε), f s‖ + (‖∫ s in (-ε)..ε, f s‖ + ‖∫ s in ε..σ2, f s‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ C1 / (2 * x) + (L * ε * (2 * ε) + C1 / (2 * x)) :=
            add_le_add (o1.trans e1) (add_le_add o2 (o3.trans e3))
        _ = 2 * L * ε ^ 2 + C1 / x := by field_simp; ring
    have hlim : Tendsto (fun ε : ℝ => 2 * L * ε ^ 2 + C1 / x) (𝓝[>] 0) (𝓝 (C1 / x)) := by
      have : Tendsto (fun ε : ℝ => 2 * L * ε ^ 2 + C1 / x) (𝓝 0) (𝓝 (2 * L * 0 ^ 2 + C1 / x)) :=
        ((continuous_const.mul (continuous_pow 2)).add continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min h1 h2)] with ε hε using hbd ε hε.1 hε.2
  set L0' : ℂ := (Real.sqrt (Real.pi / μ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))
  set K : ℝ := |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) + C1
  have hmain : ∀ x : ℝ, 0 < x → ‖(Real.sqrt x : ℂ) *
      (∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2) * (G s : ℂ)) -
      ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤
      K / Real.sqrt x := by
    intro x hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    set e : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (μ * x)) * (s : ℂ) ^ 2)
    have hec : Continuous e := by fun_prop
    -- the Fresnel part
    have hsub : (Real.sqrt x : ℂ) * ∫ s in (-σ1)..σ2, e s =
        ∫ u in (-(σ1 * Real.sqrt x))..(σ2 * Real.sqrt x),
          Complex.exp (-(Complex.I * μ) * (u : ℂ) ^ 2) := by
      have h := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ => Complex.exp (-(Complex.I * μ) * (u : ℂ) ^ 2)) (c := Real.sqrt x) hs.ne'
        (a := -σ1) (b := σ2)
      have hcongr : ∫ s in (-σ1)..σ2, e s =
          ∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * μ) * ((Real.sqrt x * s : ℝ) : ℂ) ^ 2) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [e]
        congr 1
        push_cast
        have : ((Real.sqrt x : ℝ) : ℂ) ^ 2 = x := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hx.le]
        rw [mul_pow, this]
        ring
      rw [hcongr, h, Complex.real_smul]
      have hsc : (Real.sqrt x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [show Real.sqrt x * -σ1 = -(σ1 * Real.sqrt x) by ring,
        show Real.sqrt x * σ2 = σ2 * Real.sqrt x by ring]
      push_cast
      field_simp
    have hfr := fresnel_bound μ hμ (σ1 * Real.sqrt x) (σ2 * Real.sqrt x) (by positivity)
      (by positivity)
    rw [← hsub] at hfr
    -- splitting `G = G 0 + w`
    have hsplit : ∫ s in (-σ1)..σ2, e s * (G s : ℂ) =
        (G 0 : ℂ) * (∫ s in (-σ1)..σ2, e s) + ∫ s in (-σ1)..σ2, e s * (w s : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [w]; push_cast; ring
      · exact (hec.const_mul _).intervalIntegrable _ _
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith)]
        exact hec.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hw_cont)
    have hId := hI1 x hx
    have e1 : (Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)) =
        (G 0 : ℂ) * ((Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s) - L0') +
          (Real.sqrt x : ℂ) * ∫ s in (-σ1)..σ2, e s * (w s : ℂ) := by
      rw [hsplit]; simp only [L0']; push_cast; ring
    show ‖(Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s * (G s : ℂ)) -
        ((Real.sqrt (Real.pi / μ) * G 0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤ _
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hs]
    have b1 : |G 0| * ‖(Real.sqrt x : ℂ) * (∫ s in (-σ1)..σ2, e s) - L0'‖ ≤
        |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) / Real.sqrt x := by
      refine (mul_le_mul_of_nonneg_left hfr (abs_nonneg _)).trans (le_of_eq ?_)
      field_simp
    have b2 : Real.sqrt x * ‖∫ s in (-σ1)..σ2, e s * (w s : ℂ)‖ ≤ C1 / Real.sqrt x := by
      refine (mul_le_mul_of_nonneg_left hId hs.le).trans (le_of_eq ?_)
      field_simp
      linear_combination C1 * hss
    calc _ ≤ |G 0| * (1 / (μ * σ1) + 1 / (μ * σ2)) / Real.sqrt x + C1 / Real.sqrt x :=
          add_le_add b1 b2
      _ = K / Real.sqrt x := by simp only [K]; ring
  exact ⟨K, hmain⟩


lemma log_div_le (t R : ℝ) (hR : 1 ≤ R) (hRt : R ≤ t) : (1 + Real.log t) / t ≤ (1 + Real.log R) / R := by
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  -- `(1 + log t)/t` is antitone on `[1, ∞)`
  have hmono : AntitoneOn (fun t : ℝ => (1 + Real.log t) / t) (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · exact ((continuousOn_const.add (Real.continuousOn_log.mono fun x hx => by
        simp only [Set.mem_Ici] at hx; simp; linarith)).div continuousOn_id
        fun x hx => by simp only [Set.mem_Ici] at hx; simp; linarith)
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : x ≠ 0 := by simp only [Set.mem_Ioi] at hx; linarith
      exact (((hasDerivAt_const x (1:ℝ)).add (Real.hasDerivAt_log hx0)).div (hasDerivAt_id x) hx0
        ).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      simp only [Set.mem_Ioi] at hx
      have hx0 : x ≠ 0 := by linarith
      have hd : HasDerivAt (fun t : ℝ => (1 + Real.log t) / t)
          (((0 + x⁻¹) * x - (1 + Real.log x) * 1) / x ^ 2) x :=
        ((hasDerivAt_const x (1:ℝ)).add (Real.hasDerivAt_log hx0)).div (hasDerivAt_id x) hx0
      rw [hd.deriv]
      simp only [zero_add, mul_one]
      have : 0 ≤ Real.log x := Real.log_nonneg hx.le
      rw [div_nonpos_iff]; right
      constructor
      · field_simp; linarith
      · positivity
  exact hmono (Set.mem_Ici.mpr hR) (Set.mem_Ici.mpr (hR.trans hRt)) hRt

/-- uniform tail bound for the log-Gaussian integral -/
lemma log_gauss_tail (b : ℂ) (hb : 0 ≤ b.re) (hb0 : b ≠ 0) (R T : ℝ) (hR : 1 ≤ R) (hRT : R ≤ T) :
    ‖∫ s in R..T, Complex.exp (-b * (s : ℂ) ^ 2) * (Real.log s : ℂ)‖ ≤
      2 * (2 + Real.log R) / (‖b‖ * R) := by
  have hR0 : 0 < R := by linarith
  have hpos : ∀ s ∈ Set.uIcc R T, 1 ≤ s := fun s hs => by
    rw [Set.uIcc_of_le hRT] at hs; linarith [hs.1]
  set u : ℝ → ℂ := fun s => (Real.log s : ℂ) / (-2 * b * s)
  set u' : ℝ → ℂ := fun s => ((1 - Real.log s : ℝ) : ℂ) / (-2 * b * (s : ℂ) ^ 2)
  set v : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ) ^ 2)
  set v' : ℝ → ℂ := fun s => Complex.exp (-b * (s : ℂ) ^ 2) * (-2 * b * s)
  have hu : ∀ s ∈ Set.uIcc R T, HasDerivAt u (u' s) s := by
    intro s hs
    have hs1 := hpos s hs
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < s).ne'
    have hl := (Real.hasDerivAt_log (by linarith : (s:ℝ) ≠ 0)).ofReal_comp
    have h1 : HasDerivAt (fun s : ℝ => -2 * b * (s : ℂ)) (-2 * b) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-2 * b)
    have h2 := hl.div h1 (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hs0)
    refine h2.congr_deriv ?_
    simp only [u']
    push_cast
    field_simp
    ring
  have hv : ∀ s ∈ Set.uIcc R T, HasDerivAt v (v' s) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -b * (s : ℂ) ^ 2) (-b * (2 * (s : ℂ))) s := by
      have := (((hasDerivAt_id s).ofReal_comp).pow 2).const_mul (-b)
      simpa using this
    exact h1.cexp.congr_deriv (by simp only [v']; ring)
  have hu'c : ContinuousOn u' (Set.uIcc R T) := by
    refine ContinuousOn.div ?_ (by fun_prop) fun s hs => ?_
    · exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub
        (Real.continuousOn_log.mono fun s hs => by have := hpos s hs; simp; linarith))
    · have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hpos s hs] : (0:ℝ) < s).ne'
      exact mul_ne_zero (mul_ne_zero (by norm_num) hb0) (pow_ne_zero 2 hs0)
  have hu'i : IntervalIntegrable u' volume R T := hu'c.intervalIntegrable
  have hv'i : IntervalIntegrable v' volume R T := Continuous.intervalIntegrable (by fun_prop) _ _
  have heq : ∫ s in R..T, Complex.exp (-b * (s : ℂ) ^ 2) * (Real.log s : ℂ) =
      ∫ s in R..T, u s * v' s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hpos s hs] : (0:ℝ) < s).ne'
    simp only [u, v']
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i]
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hvn : ∀ s, ‖v s‖ ≤ 1 := fun s => norm_cexp_gauss b hb s
  have hun : ∀ s, 1 ≤ s → ‖u s‖ ≤ (1 + Real.log s) / (2 * ‖b‖ * s) := by
    intro s hs
    simp only [u, norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hs), abs_of_pos (by linarith : (0:ℝ) < s)]
    norm_num
    gcongr; linarith
  have hu'n : ∀ s, 1 ≤ s → ‖u' s‖ ≤ (1 + Real.log s) / (2 * ‖b‖) * (s ^ 2)⁻¹ := by
    intro s hs
    simp only [u', norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0:ℝ) < s)]
    norm_num
    rw [div_le_iff₀ (by positivity)]
    have h1 : |1 - Real.log s| ≤ 1 + Real.log s := by
      rw [abs_le]; constructor <;> linarith [Real.log_nonneg hs]
    have : (1 + Real.log s) / (2 * ‖b‖) * (s ^ 2)⁻¹ * (2 * ‖b‖ * s ^ 2) = 1 + Real.log s := by
      field_simp
    linarith
  have hT1 : 1 ≤ T := hR.trans hRT
  have hint : ∫ s in R..T, (1 + Real.log s) / (2 * ‖b‖) * (s ^ 2)⁻¹ =
      ((2 + Real.log R) / R - (2 + Real.log T) / T) / (2 * ‖b‖) := by
    have hF : ∀ s ∈ Set.uIcc R T, HasDerivAt (fun s : ℝ => -(2 + Real.log s) / s / (2 * ‖b‖))
        ((1 + Real.log s) / (2 * ‖b‖) * (s ^ 2)⁻¹) s := by
      intro s hs
      have hs1 := hpos s hs
      have hs0 : s ≠ 0 := by linarith
      have := ((((hasDerivAt_const s (2:ℝ)).add (Real.hasDerivAt_log hs0)).neg.div
        (hasDerivAt_id s) hs0).div_const (2 * ‖b‖))
      refine this.congr_deriv ?_
      simp only [id, Pi.neg_apply, Pi.add_apply]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
    · field_simp; ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul ?_ ?_
      · exact (continuousOn_const.add (Real.continuousOn_log.mono fun s hs => by
          have := hpos s hs; simp; linarith)).div_const _
      · exact (continuousOn_pow 2).inv₀ fun s hs => pow_ne_zero 2 (by linarith [hpos s hs])
  have e3 : ‖∫ s in R..T, u' s * v s‖ ≤ (2 + Real.log R) / R / (2 * ‖b‖) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hRT).trans ?_
    refine (intervalIntegral.integral_mono_on (g := fun s => (1 + Real.log s) / (2 * ‖b‖) * (s ^ 2)⁻¹)
      hRT ((hu'i.mul_continuousOn (by fun_prop)).norm) ?_ fun s hs => ?_).trans ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul ?_ ?_
      · exact (continuousOn_const.add (Real.continuousOn_log.mono fun s hs => by
          have := hpos s hs; simp; linarith)).div_const _
      · exact (continuousOn_pow 2).inv₀ fun s hs => pow_ne_zero 2 (by linarith [hpos s hs])
    · have hs1 : 1 ≤ s := hpos s (by rw [Set.uIcc_of_le hRT]; exact hs)
      rw [norm_mul]
      have hl := Real.log_nonneg hs1
      have hnn : 0 ≤ (1 + Real.log s) / (2 * ‖b‖) * (s ^ 2)⁻¹ := by positivity
      exact (mul_le_mul (hu'n s hs1) (hvn s) (norm_nonneg _) hnn).trans_eq (mul_one _)
    · rw [hint]
      have : 0 ≤ (2 + Real.log T) / T := by
        have := Real.log_nonneg hT1; positivity
      gcongr
      linarith
  have e1 : ‖u T * v T‖ ≤ (1 + Real.log R) / (2 * ‖b‖ * R) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hvn T)).trans ((hun T hT1).trans ?_)
    have := log_div_le T R hR hRT
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
    nlinarith [hbn]
  have e2 : ‖u R * v R‖ ≤ (1 + Real.log R) / (2 * ‖b‖ * R) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hvn R)).trans (hun R hR)
  calc ‖u T * v T - u R * v R - ∫ s in R..T, u' s * v s‖
      ≤ ‖u T * v T‖ + ‖u R * v R‖ + ‖∫ s in R..T, u' s * v s‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (1 + Real.log R) / (2 * ‖b‖ * R) + (1 + Real.log R) / (2 * ‖b‖ * R) +
          (2 + Real.log R) / R / (2 * ‖b‖) := by gcongr
    _ ≤ 2 * (2 + Real.log R) / (‖b‖ * R) := by
        have hl := Real.log_nonneg hR
        have e : (1 + Real.log R) / (2 * ‖b‖ * R) + (1 + Real.log R) / (2 * ‖b‖ * R) +
            (2 + Real.log R) / R / (2 * ‖b‖) = (4 + 3 * Real.log R) / (2 * (‖b‖ * R)) := by
          field_simp; ring
        rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hbn hR0]

lemma abs_log_le (u : ℝ) (hu : 0 < u) : |Real.log u| ≤ 2 * (u ^ (-(1 / 2 : ℝ)) + u ^ (1 / 2 : ℝ)) := by
  have h1 : Real.log u ≤ u ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div hu.le (by norm_num)
  have h2 : Real.log u⁻¹ ≤ u⁻¹ ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (inv_nonneg.mpr hu.le) (by norm_num)
  rw [Real.log_inv, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at h2
  have p1 := Real.rpow_nonneg hu.le (-(1 / 2 : ℝ))
  have p2 := Real.rpow_nonneg hu.le (1 / 2 : ℝ)
  rw [abs_le]; constructor <;> linarith

/-- the log-Fresnel integral with a rate -/
lemma log_fresnel_bound (R : ℝ) (hR : 1 ≤ R) :
    ‖(∫ u in (0 : ℝ)..R, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * (Real.log u : ℂ)) -
      (-((Real.sqrt Real.pi : ℂ) / (4 * Complex.I ^ (1 / 2 : ℂ))) *
        ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * Complex.I)))‖ ≤
      2 * (2 + Real.log R) / R := by
  have hR0 : 0 < R := by linarith
  set b : ℝ → ℂ := fun ε => (ε : ℂ) + Complex.I
  set f : ℝ → ℝ → ℂ := fun ε u => Complex.exp (-b ε * (u : ℂ) ^ 2) * (Real.log u : ℂ)
  set cf : ℂ → ℂ := fun z => -((Real.sqrt Real.pi : ℂ) / (4 * z ^ (1 / 2 : ℂ))) *
    ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * z))
  have hbn : ∀ ε : ℝ, 1 ≤ ‖b ε‖ := fun ε => by
    have := Complex.abs_im_le_norm (b ε)
    simpa [b] using this
  have hb0 : ∀ ε, b ε ≠ 0 := fun ε h => by have := hbn ε; rw [h, norm_zero] at this; linarith
  have hmeas : ∀ ε, AEStronglyMeasurable (f ε) volume := fun ε =>
    ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-b ε * (u : ℂ) ^ 2)).aestronglyMeasurable).mul
      ((Complex.measurable_ofReal.comp Real.measurable_log).aestronglyMeasurable)
  -- the bound for `ε > 0`
  have hpos : ∀ ε : ℝ, 0 < ε → ‖(∫ u in (0 : ℝ)..R, f ε u) - cf (b ε)‖ ≤ 2 * (2 + Real.log R) / R := by
    intro ε hε
    have hre : 0 < (b ε).re := by simp [b, hε]
    have hint : IntegrableOn (f ε) (Set.Ioi 0) := by
      have hg := ((integrableOn_rpow_mul_exp_neg_mul_sq hε (s := -(1 / 2 : ℝ)) (by norm_num)).add
        (integrableOn_rpow_mul_exp_neg_mul_sq hε (s := (1 / 2 : ℝ)) (by norm_num))).const_mul 2
      refine hg.mono' (hmeas ε).restrict ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      have hu0 : 0 < u := hu
      simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hn : ‖Complex.exp (-b ε * (u : ℂ) ^ 2)‖ = Real.exp (-ε * u ^ 2) := by
        rw [Complex.norm_exp]; congr 1
        have e : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [e]
        simp only [b, neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im]
        ring
      rw [hn]
      have := abs_log_le u hu0
      have he := Real.exp_pos (-ε * u ^ 2)
      calc Real.exp (-ε * u ^ 2) * |Real.log u| ≤
          Real.exp (-ε * u ^ 2) * (2 * (u ^ (-(1 / 2 : ℝ)) + u ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left this he.le
        _ = 2 * (u ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * u ^ 2) +
            u ^ (1 / 2 : ℝ) * Real.exp (-ε * u ^ 2)) := by ring
    have hfull := RoughSurfaceScattering.log_gauss_integral (b ε) hre
    have hlim : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, f ε u) atTop
        (𝓝 (∫ u in Set.Ioi (0 : ℝ), f ε u)) := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    have hii : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → IntervalIntegrable (f ε) volume p q := by
      intro p q hp hq
      rw [intervalIntegrable_iff]
      exact hint.mono_set fun u hu => lt_of_le_of_lt (le_min hp hq) hu.1
    have hbd : ∀ᶠ T in atTop, ‖(∫ u in (0 : ℝ)..R, f ε u) - ∫ u in (0 : ℝ)..T, f ε u‖ ≤
        2 * (2 + Real.log R) / (‖b ε‖ * R) := by
      filter_upwards [eventually_ge_atTop R] with T hT
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 R le_rfl hR0.le)
        (hii R T hR0.le (hR0.le.trans hT))]
      rw [show ∀ x y : ℂ, x - (x + y) = -y from fun x y => by ring, norm_neg]
      exact log_gauss_tail (b ε) hre.le (hb0 ε) R T hR hT
    have h1 := le_of_tendsto ((tendsto_const_nhds.sub hlim).norm) hbd
    rw [hfull] at h1
    refine h1.trans ?_
    have hl := Real.log_nonneg hR
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [hbn ε])
  -- the limit `ε → 0⁺`
  set F : ℝ → ℂ := fun ε => (∫ u in (0 : ℝ)..R, f ε u) - cf (b ε)
  have hI0 : (Complex.I : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp
  have h4I : (4 * Complex.I : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right; simp
  have hsq0 : Complex.I ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]; exact Complex.exp_ne_zero _
  have hcf : ContinuousAt cf Complex.I := by
    have hc1 : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) Complex.I :=
      continuousAt_cpow_const (b := (1 / 2 : ℂ)) hI0
    have hc2 : ContinuousAt (fun z : ℂ => Complex.log (4 * z)) Complex.I :=
      (continuousAt_clog h4I).comp (continuousAt_const.mul continuousAt_id)
    exact ((continuousAt_const.div (continuousAt_const.mul hc1)
      (mul_ne_zero (by norm_num) hsq0)).neg).mul (continuousAt_const.add hc2)
  have hb_c : Continuous b := by simp only [b]; fun_prop
  have hFt : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
    refine Tendsto.sub ?_ ?_
    · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun u => |Real.log u|) (Eventually.of_forall fun ε => (hmeas ε).restrict) ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine ae_of_all _ fun u _ => ?_
        simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        exact norm_cexp_gauss (b ε) (by simp [b]; exact (le_of_lt hε)) u
      · exact (intervalIntegral.intervalIntegrable_log' (a := 0) (b := R)).abs
      · refine ae_of_all _ fun u _ => ?_
        have : Continuous fun ε : ℝ => f ε u := by simp only [f, b]; fun_prop
        exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · have hb0' : b 0 = Complex.I := by simp [b]
      have h := hcf
      rw [← hb0'] at h
      have hc : ContinuousAt (fun ε => cf (b ε)) 0 := h.comp hb_c.continuousAt
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hF0 : ‖F 0‖ ≤ 2 * (2 + Real.log R) / R := by
    refine le_of_tendsto hFt.norm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hpos ε hε
  have e : F 0 = (∫ u in (0 : ℝ)..R, Complex.exp (-Complex.I * (u : ℂ) ^ 2) * (Real.log u : ℂ)) -
      cf Complex.I := by
    simp [F, f, b]
  rw [e] at hF0
  exact hF0


/-- one-sided Fresnel bound -/
lemma fresnel_half (R : ℝ) (hR : 0 < R) :
    ‖(∫ u in (0 : ℝ)..R, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) -
      (Real.sqrt Real.pi / 2 : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))‖ ≤ 1 / R := by
  have h := fresnel_bound 1 one_pos R R hR hR
  set f : ℝ → ℂ := fun u => Complex.exp (-Complex.I * (u : ℂ) ^ 2)
  have hfi : ∀ p q : ℝ, IntervalIntegrable f volume p q :=
    fun p q => Continuous.intervalIntegrable (by fun_prop) p q
  have hsym : ∫ u in (-R)..0, f u = ∫ u in (0 : ℝ)..R, f u := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := R) f
    rw [neg_zero] at this
    rw [← this]; simp only [f, Complex.ofReal_neg, neg_sq]
  have e : ∫ u in (-R)..R, Complex.exp (-(Complex.I * (1 : ℝ)) * (u : ℂ) ^ 2) =
      2 * ∫ u in (0 : ℝ)..R, f u := by
    rw [show (fun u : ℝ => Complex.exp (-(Complex.I * ((1 : ℝ) : ℂ)) * (u : ℂ) ^ 2)) = f by
      funext u; simp [f]]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfi (-R) 0) (hfi 0 R), hsym]; ring
  rw [e, div_one, one_mul] at h
  have h2 : ‖(2 : ℂ) * ((∫ u in (0 : ℝ)..R, f u) -
      (Real.sqrt Real.pi / 2 : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4)))‖ ≤ 2 / R := by
    refine le_of_eq_of_le ?_ (h.trans (le_of_eq (by ring)))
    congr 1; push_cast; ring
  rw [norm_mul, Complex.norm_ofNat] at h2
  rw [show 1 / R = (2 / R) / 2 by ring]
  exact (le_div_iff₀ (by norm_num)).mpr (by linarith)

/-- the main logarithmic term -/
lemma log_main (x : ℝ) (hx : 1 ≤ x) :
    ‖(Real.sqrt x : ℂ) * (∫ s in (0 : ℝ)..1,
        Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) * (Real.log s : ℂ)) -
      ((-((Real.sqrt Real.pi : ℂ) / (4 * Complex.I ^ (1 / 2 : ℂ))) *
        ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * Complex.I))) -
        (Real.log (Real.sqrt x) : ℂ) * ((Real.sqrt Real.pi / 2 : ℂ) *
          Complex.exp (-(Complex.I * Real.pi / 4))))‖ ≤
      (2 * (2 + Real.log (Real.sqrt x)) + Real.log (Real.sqrt x)) / Real.sqrt x := by
  set R := Real.sqrt x with hRdef
  have hR1 : 1 ≤ R := by rw [hRdef]; exact Real.one_le_sqrt.mpr hx
  have hR0 : 0 < R := by linarith
  have hRR : R * R = x := Real.mul_self_sqrt (by linarith)
  set f : ℝ → ℂ := fun u => Complex.exp (-Complex.I * (u : ℂ) ^ 2)
  set fl : ℝ → ℂ := fun u => f u * (Real.log u : ℂ)
  -- substitution `u = R s`
  have hsub : (R : ℂ) * (∫ s in (0 : ℝ)..1,
        Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) * (Real.log s : ℂ)) =
      (∫ u in (0 : ℝ)..R, fl u) - (Real.log R : ℂ) * ∫ u in (0 : ℝ)..R, f u := by
    have hc := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => f u * ((Real.log u : ℂ) - (Real.log R : ℂ))) (c := R) hR0.ne' (a := 0) (b := 1)
    have hcongr : ∫ s in (0 : ℝ)..1,
        Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) * (Real.log s : ℂ) =
        ∫ s in (0 : ℝ)..1, f (R * s) * ((Real.log (R * s) : ℂ) - (Real.log R : ℂ)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [Real.log_mul hR0.ne' hs.1.ne']
      simp only [f]
      push_cast
      congr 1
      · congr 1
        rw [show ((R : ℂ) * s) ^ 2 = (R : ℂ) ^ 2 * s ^ 2 by ring,
          show (R : ℂ) ^ 2 = x by rw [← hRR]; push_cast; ring]
        ring
      · ring
    rw [hcongr, hc, Complex.real_smul, mul_zero, mul_one]
    have hR0' : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    have hlogi : IntervalIntegrable (fun u : ℝ => (Real.log u : ℂ)) volume 0 R :=
      intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
        (intervalIntegral.intervalIntegrable_log' (a := 0) (b := R))).ofReal)
    have hfli : IntervalIntegrable fl volume 0 R := by
      have := hlogi.continuousOn_mul (g := f) (by fun_prop)
      exact this
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub hfli (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const]
    rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hR0', one_mul]
    ring
  rw [hsub]
  have b1 := log_fresnel_bound R hR1
  have b2 := fresnel_half R hR0
  have hl : 0 ≤ Real.log R := Real.log_nonneg hR1
  set Cl : ℂ := -((Real.sqrt Real.pi : ℂ) / (4 * Complex.I ^ (1 / 2 : ℂ))) *
    ((Real.eulerMascheroniConstant : ℂ) + Complex.log (4 * Complex.I))
  set Fh : ℂ := (Real.sqrt Real.pi / 2 : ℂ) * Complex.exp (-(Complex.I * Real.pi / 4))
  have e : (∫ u in (0 : ℝ)..R, fl u) - (Real.log R : ℂ) * (∫ u in (0 : ℝ)..R, f u) -
      (Cl - (Real.log R : ℂ) * Fh) =
      ((∫ u in (0 : ℝ)..R, fl u) - Cl) - (Real.log R : ℂ) * ((∫ u in (0 : ℝ)..R, f u) - Fh) := by
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  have b2' : Real.log R * ‖(∫ u in (0 : ℝ)..R, f u) - Fh‖ ≤ Real.log R / R := by
    have := mul_le_mul_of_nonneg_left b2 hl
    rwa [mul_one_div] at this
  calc _ ≤ 2 * (2 + Real.log R) / R + Real.log R / R := add_le_add b1 b2'
    _ = _ := by ring

lemma slog_le (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 1) : s * |Real.log s| ≤ 1 := by
  have := Real.abs_log_mul_self_lt s h0 h1
  rw [abs_mul, abs_of_pos h0] at this
  linarith

/-- the logarithmic remainder is `O((1 + log x)/x)` -/
lemma log_rem (H H' : ℝ → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' s) s) (hc : ContinuousOn H' (Set.Icc 0 1))
    (hb1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |H s - H 0| ≤ M * s ^ 2)
    (hb2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |H' s| ≤ M * s) (x : ℝ) (hx : 1 ≤ x) :
    ‖∫ s in (0 : ℝ)..1, Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) *
      ((Real.log s * (H s - H 0) : ℝ) : ℂ)‖ ≤ M * (5 + Real.log x) / x := by
  have hx0 : 0 < x := by linarith
  set ε := 1 / Real.sqrt x with hεdef
  have hsx : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one (by linarith)]; exact hsx
  have hεε : ε * ε = 1 / x := by
    rw [hεdef, div_mul_div_comm, one_mul, Real.mul_self_sqrt hx0.le]
  have hlogε : |Real.log ε| = Real.log x / 2 := by
    rw [hεdef, one_div, Real.log_inv, abs_neg, Real.log_sqrt hx0.le,
      abs_of_nonneg (by have := Real.log_nonneg hx; linarith)]
  set w : ℝ → ℝ := fun s => Real.log s * (H s - H 0)
  set g : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) * (w s : ℂ)
  have hHc : ContinuousOn H (Set.Icc 0 1) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hlogi : IntervalIntegrable (fun s : ℝ => Real.log s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'
  have hwi : ∀ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable g volume p q := by
    intro p q hp hq
    have hsub : Set.uIcc p q ⊆ Set.Icc 0 1 := Set.uIcc_subset_Icc hp hq
    have hl : IntervalIntegrable (fun s : ℝ => Real.log s) volume p q :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable w volume p q :=
      hl.mul_continuousOn (hHc.mono hsub |>.sub continuousOn_const)
    have h2 : IntervalIntegrable (fun s => (w s : ℂ)) volume p q :=
      intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp h1).ofReal)
    exact h2.continuousOn_mul (by fun_prop)
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have mε : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0.le, hε1⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hwi 0 ε m0 mε) (hwi ε 1 mε m1)]
  -- inner window
  have hin : ‖∫ s in (0 : ℝ)..ε, g s‖ ≤ M * ε * |ε - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le hε0.le] at hs
    have hs1 : s ≤ 1 := hs.2.trans hε1
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [show -(Complex.I * ((1 : ℂ) * (x : ℂ))) * (s : ℂ) ^ 2 = ((-(x * s ^ 2)) : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [w, abs_mul]
    have := hb1 s ⟨hs.1.le, hs1⟩
    have hsl := slog_le s hs.1 hs1
    calc |Real.log s| * |H s - H 0| ≤ |Real.log s| * (M * s ^ 2) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = M * s * (s * |Real.log s|) := by ring
      _ ≤ M * s * 1 := mul_le_mul_of_nonneg_left hsl (mul_nonneg hM0 hs.1.le)
      _ ≤ M * ε := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hs.2 hM0
  -- outer part
  have hsub : Set.Icc ε 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hε0.le le_rfl
  set w' : ℝ → ℝ := fun s => (1 / s) * (H s - H 0) + Real.log s * H' s
  have hout := quad_outer 1 x one_pos hx0 w w' ε 1 M (M * (1 + 2 * |Real.log ε|)) hε1
    (fun s hs => (lt_of_lt_of_le hε0 hs.1).ne')
    (fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
      have := (Real.hasDerivAt_log hs0.ne').mul ((hd s (hsub hs)).sub_const (H 0))
      refine this.congr_deriv ?_
      simp only [w']; ring)
    (by
      refine ContinuousOn.add ?_ ?_
      · exact ((continuousOn_const.div continuousOn_id fun s hs =>
          (lt_of_lt_of_le hε0 hs.1).ne').mul ((hHc.mono hsub).sub continuousOn_const))
      · exact (Real.continuousOn_log.mono fun s hs => by
          simp; exact (lt_of_lt_of_le hε0 hs.1).ne').mul (hc.mono hsub))
    (((Real.continuousOn_log.mono fun s hs => by
      simp; exact (lt_of_lt_of_le hε0 hs.1).ne').mul ((hHc.mono hsub).sub continuousOn_const)))
    (fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
      simp only [w, abs_mul]
      have := hb1 s (hsub hs)
      have hsl := slog_le s hs0 hs.2
      rw [abs_of_pos hs0]
      calc |Real.log s| * |H s - H 0| ≤ |Real.log s| * (M * s ^ 2) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = M * s * (s * |Real.log s|) := by ring
        _ ≤ M * s := by nlinarith [mul_nonneg hM0 hs0.le])
    (fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
      have hls : |Real.log s| ≤ |Real.log ε| := by
        rw [abs_of_nonpos (Real.log_nonpos hs0.le hs.2), abs_of_nonpos (Real.log_nonpos hε0.le hε1)]
        linarith [Real.log_le_log hε0 hs.1]
      simp only [w, w']
      have e : (1 / s * (H s - H 0) + Real.log s * H' s) * s - Real.log s * (H s - H 0) =
          (H s - H 0) + Real.log s * (s * H' s) - Real.log s * (H s - H 0) := by
        field_simp
      rw [e]
      have a1 := hb1 s (hsub hs)
      have a2 := hb2 s (hsub hs)
      have a3 : |Real.log s * (s * H' s)| ≤ |Real.log ε| * (M * s ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hs0]
        calc |Real.log s| * (s * |H' s|) ≤ |Real.log ε| * (s * (M * s)) := by
              gcongr
          _ = _ := by ring
      have a4 : |Real.log s * (H s - H 0)| ≤ |Real.log ε| * (M * s ^ 2) := by
        rw [abs_mul]; exact mul_le_mul hls a1 (abs_nonneg _) (abs_nonneg _)
      calc |(H s - H 0) + Real.log s * (s * H' s) - Real.log s * (H s - H 0)|
          ≤ |H s - H 0| + |Real.log s * (s * H' s)| + |Real.log s * (H s - H 0)| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ M * s ^ 2 + |Real.log ε| * (M * s ^ 2) + |Real.log ε| * (M * s ^ 2) := by gcongr
        _ = M * (1 + 2 * |Real.log ε|) * s ^ 2 := by ring)
  rw [hlogε] at hout
  refine (norm_add_le _ _).trans ?_
  have hin' : ‖∫ s in (0 : ℝ)..ε, g s‖ ≤ M / x := by
    rw [sub_zero, abs_of_pos hε0] at hin
    calc _ ≤ M * ε * ε := hin
      _ = M * (ε * ε) := by ring
      _ = M / x := by rw [hεε]; ring
  have hl := Real.log_nonneg hx
  have hout' : ‖∫ s in ε..1, g s‖ ≤ M * (3 + Real.log x) / (2 * x) := by
    refine hout.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hM0 hε0.le, mul_nonneg (mul_nonneg hM0 hl) hε0.le]
  calc _ ≤ M / x + M * (3 + Real.log x) / (2 * x) := add_le_add hin' hout'
    _ ≤ M * (5 + Real.log x) / x := by
      rw [div_add_div _ _ hx0.ne' (by positivity), div_le_div_iff₀ (by positivity) hx0]
      nlinarith [mul_nonneg hM0 hl, mul_nonneg hM0 hx0.le, mul_nonneg (mul_nonneg hM0 hl) hx0.le]


noncomputable def sθ (θ : ℝ) : ℝ := Real.sqrt 2 * Real.sin (θ / 2)

lemma sθ_facts (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    0 < sθ θ ∧ sθ θ ^ 2 = 1 - Real.cos θ ∧ 2 - sθ θ ^ 2 = 2 * Real.cos (θ / 2) ^ 2 ∧
      Real.log (Real.sin θ) = Real.log (sθ θ) + Real.log (2 - sθ θ ^ 2) / 2 ∧
      2 / Real.sqrt (2 - sθ θ ^ 2) * (Real.sqrt 2 / 2 * Real.cos (θ / 2)) = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hcp : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    rw [this]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hpos : 0 < sθ θ := by unfold sθ; positivity
  have hsq : sθ θ ^ 2 = 1 - Real.cos θ := by
    unfold sθ; rw [mul_pow, hs2, hcos]; ring
  have h2 : 2 - sθ θ ^ 2 = 2 * Real.cos (θ / 2) ^ 2 := by
    unfold sθ; rw [mul_pow, hs2]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsqrt : Real.sqrt (2 - sθ θ ^ 2) = Real.sqrt 2 * Real.cos (θ / 2) := by
    rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq hcp.le]
  refine ⟨hpos, hsq, h2, ?_, ?_⟩
  · have hsin : Real.sin θ = sθ θ * Real.sqrt (2 - sθ θ ^ 2) := by
      rw [hsqrt]; unfold sθ
      have := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      rw [this]
      linear_combination (-(Real.sin (θ / 2) * Real.cos (θ / 2))) * hs2
    have hq : 0 < 2 - sθ θ ^ 2 := by rw [h2]; positivity
    rw [hsin, Real.log_mul hpos.ne' (Real.sqrt_pos.mpr hq).ne', Real.log_sqrt hq.le]
  · rw [hsqrt]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp

lemma sθ_zero : sθ 0 = 0 := by simp [sθ]

lemma sθ_pi_div_two : sθ (π / 2) = 1 := by
  unfold sθ
  rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four]
  have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  field_simp
  nlinarith [this]

lemma hasDerivAt_sθ (θ : ℝ) : HasDerivAt sθ (Real.sqrt 2 / 2 * Real.cos (θ / 2)) θ := by
  have := ((Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).const_mul
    (Real.sqrt 2)
  exact this.congr_deriv (by ring)

lemma subst_theta (m : ℝ → ℝ) (hm : Continuous m) (x A : ℝ) :
    ∫ θ in (0 : ℝ)..(π / 2), Complex.exp (Complex.I * (x * Real.cos θ)) *
      ((m (sθ θ) * (A + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ) =
    ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (x * (1 - s ^ 2))) *
      ((m s * (2 / Real.sqrt (2 - s ^ 2)) * (A + 2 * Real.log s + Real.log (2 - s ^ 2)) : ℝ) : ℂ) := by
  set G : ℝ → ℂ := fun s => Complex.exp (Complex.I * (x * (1 - s ^ 2))) *
      ((m s * (2 / Real.sqrt (2 - s ^ 2)) * (A + 2 * Real.log s + Real.log (2 - s ^ 2)) : ℝ) : ℂ)
  set f' : ℝ → ℝ := fun θ => Real.sqrt 2 / 2 * Real.cos (θ / 2)
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have hsc : Continuous sθ := by unfold sθ; fun_prop
  -- pointwise identity on `(0, π/2]`
  have hpt : ∀ θ ∈ Set.Ioc (0 : ℝ) (π / 2), Complex.exp (Complex.I * (x * Real.cos θ)) *
      ((m (sθ θ) * (A + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ) = f' θ • G (sθ θ) := by
    intro θ hθ
    obtain ⟨hp, hsq, h2, hlog, hone⟩ := sθ_facts θ hθ.1 hθ.2
    simp only [G, f', Complex.real_smul]
    have hc : ((1 : ℂ) - (sθ θ : ℂ) ^ 2) = (Real.cos θ : ℂ) := by
      have : 1 - sθ θ ^ 2 = Real.cos θ := by linarith
      exact_mod_cast this
    rw [hc]
    rw [show ∀ (a : ℝ) (e : ℂ) (b : ℝ), (a : ℂ) * (e * (b : ℂ)) = e * ((a * b : ℝ) : ℂ) from
      fun a e b => by push_cast; ring]
    congr 2
    rw [hlog]
    calc m (sθ θ) * (A + 2 * (Real.log (sθ θ) + Real.log (2 - sθ θ ^ 2) / 2))
        = m (sθ θ) * (A + 2 * Real.log (sθ θ) + Real.log (2 - sθ θ ^ 2)) * 1 := by ring
      _ = _ := by rw [← hone]; ring
  -- integrability of the logarithmic weights
  have hlogsin : IntervalIntegrable (fun θ => A + 2 * Real.log (Real.sin θ)) volume 0 (π / 2) :=
    intervalIntegrable_const.add ((intervalIntegrable_log_sin (a := 0) (b := π / 2)).const_mul 2)
  have hLHS : IntervalIntegrable (fun θ => Complex.exp (Complex.I * (x * Real.cos θ)) *
      ((m (sθ θ) * (A + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ)) volume 0 (π / 2) := by
    have h1 : IntervalIntegrable (fun θ => m (sθ θ) * (A + 2 * Real.log (Real.sin θ))) volume 0 (π / 2) :=
      hlogsin.continuousOn_mul (hm.comp hsc).continuousOn
    have h2 : IntervalIntegrable (fun θ => ((m (sθ θ) * (A + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ))
        volume 0 (π / 2) := intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp h1).ofReal)
    exact h2.continuousOn_mul (by fun_prop)
  have hc2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 ≤ 2 - s ^ 2 := fun s hs => by nlinarith [hs.1, hs.2]
  have hcoef : ContinuousOn (fun s : ℝ => m s * (2 / Real.sqrt (2 - s ^ 2))) (Set.Icc 0 1) :=
    hm.continuousOn.mul (continuousOn_const.div (by fun_prop) fun s hs =>
      (Real.sqrt_pos.mpr (by linarith [hc2 s hs])).ne')
  have hGint : IntegrableOn G (Set.Icc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    have hl : IntervalIntegrable (fun s : ℝ => A + 2 * Real.log s + Real.log (2 - s ^ 2)) volume 0 1 := by
      refine (intervalIntegrable_const.add
        ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).const_mul 2)).add ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact Real.continuousOn_log.comp (by fun_prop) fun s hs => by
        have := hc2 s hs
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; intro h; linarith
    have h1 := hl.continuousOn_mul (by rw [Set.uIcc_of_le zero_le_one]; exact hcoef)
    have h2 : IntervalIntegrable (fun s => ((m s * (2 / Real.sqrt (2 - s ^ 2)) *
        (A + 2 * Real.log s + Real.log (2 - s ^ 2)) : ℝ) : ℂ)) volume 0 1 :=
      intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp h1).ofReal)
    exact h2.continuousOn_mul (by fun_prop)
  have himg : sθ '' Set.uIcc 0 (π / 2) ⊆ Set.Icc 0 1 := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Set.uIcc_of_le hπ] at hθ
    rcases eq_or_lt_of_le hθ.1 with h | h
    · rw [← h, sθ_zero]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨hp, hsq, -, -, -⟩ := sθ_facts θ h hθ.2
      have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, h], hθ.2⟩
      exact ⟨hp.le, by nlinarith⟩
  have himg' : sθ '' Set.Ioo (min 0 (π / 2)) (max 0 (π / 2)) ⊆ Set.Ioo 0 1 := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [min_eq_left hπ, max_eq_right hπ] at hθ
    obtain ⟨hp, hsq, -, -, -⟩ := sθ_facts θ hθ.1 hθ.2.le
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
    exact ⟨hp, by nlinarith⟩
  have hGc : ContinuousOn G (Set.Ioo 0 1) := by
    intro s hs
    have hs0 : s ≠ 0 := hs.1.ne'
    have hq : 0 < 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hr : ContinuousAt (fun s : ℝ => m s * (2 / Real.sqrt (2 - s ^ 2)) *
        (A + 2 * Real.log s + Real.log (2 - s ^ 2))) s := by
      have hsq : ContinuousAt (fun s : ℝ => Real.sqrt (2 - s ^ 2)) s :=
        (continuousAt_const.sub (continuousAt_id.pow 2)).sqrt
      have hdiv : ContinuousAt (fun s : ℝ => 2 / Real.sqrt (2 - s ^ 2)) s :=
        continuousAt_const.div hsq (Real.sqrt_pos.mpr hq).ne'
      have hlog2 : ContinuousAt (fun s : ℝ => Real.log (2 - s ^ 2)) s :=
        (continuousAt_const.sub (continuousAt_id.pow 2)).log hq.ne'
      have hw : ContinuousAt (fun s : ℝ => A + 2 * Real.log s + Real.log (2 - s ^ 2)) s :=
        (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_log hs0))).add hlog2
      exact (hm.continuousAt.mul hdiv).mul hw
    exact ((by fun_prop : Continuous fun s : ℝ => Complex.exp (Complex.I * (x * (1 - s ^ 2))))
      |>.continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp hr)).continuousWithinAt
  have hg2 : IntegrableOn (fun θ => f' θ • (G ∘ sθ) θ) (Set.uIcc 0 (π / 2)) := by
    rw [Set.uIcc_of_le hπ, integrableOn_Icc_iff_integrableOn_Ioc]
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp hLHS
    exact this.congr_fun (fun θ hθ => hpt θ hθ) measurableSet_Ioc
  have hcomp := intervalIntegral.integral_deriv_smul_comp''' (a := 0) (b := π / 2) (f := sθ)
    (f' := f') (g := G) hsc.continuousOn (fun θ _ => (hasDerivAt_sθ θ).hasDerivWithinAt)
    (hGc.mono himg') (hGint.mono_set himg) hg2
  rw [sθ_zero, sθ_pi_div_two] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ => ?_)
  rw [Set.uIoc_of_le hπ] at hθ
  exact hpt θ hθ


lemma Cl_eq : -((Real.sqrt π : ℂ) / (4 * Complex.I ^ (1 / 2 : ℂ))) *
      ((eulerMascheroniConstant : ℂ) + Complex.log (4 * Complex.I)) =
    -((Real.sqrt π : ℂ) / 4) * Complex.exp (-(Complex.I * π / 4)) *
      ((eulerMascheroniConstant : ℂ) + 2 * (Real.log 2 : ℂ) + Complex.I * π / 2) := by
  have h1 : Complex.I ^ (1 / 2 : ℂ) = Complex.exp (Complex.I * π / 4) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]; congr 1; ring
  have h2 : Complex.log (4 * Complex.I) = 2 * (Real.log 2 : ℂ) + Complex.I * π / 2 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.log_ofReal_mul (by norm_num)
      Complex.I_ne_zero, Complex.log_I, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [h1, h2, Complex.exp_neg]
  have hne : Complex.exp (Complex.I * π / 4) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

/-- smooth even functions: second-order bounds at `0` -/
lemma even_taylor (H : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U) (hIU : Set.Icc (-1 : ℝ) 1 ⊆ U)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H U) (hev : ∀ s, H (-s) = H s) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (deriv H s) s) ∧
      ContinuousOn (deriv H) (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |H s - H 0| ≤ M * s ^ 2) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv H s| ≤ M * s) := by
  have hH1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv H) U := hH.deriv_of_isOpen hU (by simp)
  have hd : ∀ s ∈ U, HasDerivAt H (deriv H s) s := fun s hs =>
    ((hH.differentiableOn (by simp)) s hs).differentiableAt (hU.mem_nhds hs) |>.hasDerivAt
  have hd1 : ∀ s ∈ U, HasDerivAt (deriv H) (deriv (deriv H) s) s := fun s hs =>
    ((hH1.differentiableOn (by simp)) s hs).differentiableAt (hU.mem_nhds hs) |>.hasDerivAt
  have h0U : (0 : ℝ) ∈ U := hIU ⟨by norm_num, by norm_num⟩
  have hH2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv H)) U := hH1.deriv_of_isOpen hU (by simp)
  have h0U : (0 : ℝ) ∈ U := hIU ⟨by norm_num, by norm_num⟩
  -- `H'(0) = 0`
  have hd0 : deriv H 0 = 0 := by
    have h1 := hd 0 h0U
    have h1' : HasDerivAt H (deriv H 0) (-(0 : ℝ)) := by rw [neg_zero]; exact h1
    have h2 : HasDerivAt (fun s => H (-s)) (deriv H 0 * -1) 0 :=
      h1'.comp (0 : ℝ) (hasDerivAt_neg 0)
    have e : (fun s => H (-s)) = H := funext hev
    rw [e] at h2
    have := h1.unique h2
    linarith
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ U := fun s hs => hIU ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hH2.continuousOn.mono hsub)
  set M := max M0 0
  have hMn : 0 ≤ M := le_max_right _ _
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hb2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv H s| ≤ M * s := by
    intro s hs
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv H) (f' := deriv (deriv H)) (C := M)
      (fun r hr => (hd1 r (hsub hr)).hasDerivWithinAt)
      (fun r hr => (hM0 r hr).trans (le_max_left _ _)) m0 hs
    rw [hd0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at this
    exact this
  refine ⟨M, hMn, fun s hs => hd s (hsub hs), (hH1.continuousOn.mono hsub), fun s hs => ?_, hb2⟩
  have hsub2 : Set.Icc (0 : ℝ) s ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc le_rfl hs.2
  have := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := H) (f' := deriv H) (C := M * s)
    (fun r hr => (hd r (hsub (hsub2 hr))).hasDerivWithinAt)
    (fun r hr => by
      rw [Real.norm_eq_abs]
      exact (hb2 r (hsub2 hr)).trans (mul_le_mul_of_nonneg_left hr.2 hMn))
    ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at this
  calc |H s - H 0| ≤ M * s * s := this
    _ = M * s ^ 2 := by ring

lemma half_even (φ : ℝ → ℂ) (hφ : ∀ s, φ (-s) = φ s) (hi : IntervalIntegrable φ volume (-1) 1) :
    ∫ s in (0 : ℝ)..1, φ s = (1 / 2 : ℂ) * ∫ s in (-1 : ℝ)..1, φ s := by
  have hi1 : IntervalIntegrable φ volume (-1) 0 := hi.mono_set (by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc le_rfl (by norm_num))
  have hi2 : IntervalIntegrable φ volume 0 1 := hi.mono_set (by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) φ
  rw [neg_zero] at h
  simp only [hφ] at h
  rw [← h]; ring

lemma log_div_sqrt_tendsto : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.sqrt_eq_rpow]


/-- the main asymptotic for `∫₀^{π/2} e^{ix cos θ} m(sθ θ) (γ + log 2x + 2 log sin θ) dθ` -/
theorem Z_asym (m : ℝ → ℝ) (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hev : ∀ s, m (-s) = m s) :
    Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) * (∫ θ in (0 : ℝ)..(π / 2),
        Complex.exp (Complex.I * (x * Real.cos θ)) *
          ((m (sθ θ) * ((eulerMascheroniConstant + Real.log (2 * x)) +
            2 * Real.log (Real.sin θ)) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * x) * (-((Real.sqrt 2 * m 0 : ℝ) : ℂ) * ((Real.sqrt π : ℂ) / 2) *
        (Complex.I * π / 2) * Complex.exp (-(Complex.I * π / 4)))) atTop (𝓝 0) := by
  set U : Set ℝ := Set.Ioo (-1 - 1 / 4) (1 + 1 / 4) with hUdef
  have hUo : IsOpen U := isOpen_Ioo
  have hIU : Set.Icc (-1 : ℝ) 1 ⊆ U := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hq : ∀ s ∈ U, 0 < 2 - s ^ 2 := fun s hs => by nlinarith [hs.1, hs.2]
  set H : ℝ → ℝ := fun s => m s * (2 / Real.sqrt (2 - s ^ 2)) with hHdef
  set Hk : ℝ → ℝ := fun s => H s * Real.log (2 - s ^ 2) with hHkdef
  have hsqC : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (2 - s ^ 2)) U := fun s hs =>
    ((Real.contDiffAt_sqrt (hq s hs).ne').comp s (f := fun s : ℝ => 2 - s ^ 2)
      (by fun_prop)).contDiffWithinAt
  have hHC : ContDiffOn ℝ (⊤ : ℕ∞) H U :=
    hm.contDiffOn.mul (contDiffOn_const.div hsqC fun s hs => (Real.sqrt_pos.mpr (hq s hs)).ne')
  have hHkC : ContDiffOn ℝ (⊤ : ℕ∞) Hk U :=
    hHC.mul (fun s hs => ((Real.contDiffAt_log.mpr (hq s hs).ne').comp s
      (f := fun s : ℝ => 2 - s ^ 2) (by fun_prop)).contDiffWithinAt)
  have hHev : ∀ s, H (-s) = H s := fun s => by simp only [H, hev, neg_sq]
  have hHkev : ∀ s, Hk (-s) = Hk s := fun s => by simp only [Hk, hHev, neg_sq]
  obtain ⟨K1, hK1⟩ := qpa_rate 1 one_pos 1 1 (1 / 4) one_pos one_pos (by norm_num) H hHC
  obtain ⟨K2, hK2⟩ := qpa_rate 1 one_pos 1 1 (1 / 4) one_pos one_pos (by norm_num) Hk hHkC
  obtain ⟨M, hM0, hHd, hHdc, hb1, hb2⟩ := even_taylor H U hUo hIU hHC hHev
  have hH0 : H 0 = Real.sqrt 2 * m 0 := by
    simp only [H]; rw [show (2 : ℝ) - 0 ^ 2 = 2 by norm_num]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  have hHk0 : Hk 0 = H 0 * Real.log 2 := by simp only [Hk]; norm_num
  set F : ℂ := Complex.exp (-(Complex.I * π / 4)) with hFdef
  set Cl : ℂ := -((Real.sqrt π : ℂ) / (4 * Complex.I ^ (1 / 2 : ℂ))) *
    ((eulerMascheroniConstant : ℂ) + Complex.log (4 * Complex.I)) with hCldef
  have hCl : Cl = -((Real.sqrt π : ℂ) / 4) * F *
      ((eulerMascheroniConstant : ℂ) + 2 * (Real.log 2 : ℂ) + Complex.I * π / 2) := Cl_eq
  set K1' := max K1 0
  set K2' := max K2 0
  set B : ℝ → ℝ := fun x => (eulerMascheroniConstant + Real.log 2 + Real.log x) * (K1' / 2) /
      Real.sqrt x + (K2' / 2) / Real.sqrt x +
    2 * |H 0| * ((2 * (2 + Real.log (Real.sqrt x)) + Real.log (Real.sqrt x)) / Real.sqrt x) +
    2 * (M * (5 + Real.log x) / Real.sqrt x)
  have hbound : ∀ x : ℝ, 1 ≤ x → ‖(Real.sqrt x : ℂ) * (∫ θ in (0 : ℝ)..(π / 2),
        Complex.exp (Complex.I * (x * Real.cos θ)) *
          ((m (sθ θ) * ((eulerMascheroniConstant + Real.log (2 * x)) +
            2 * Real.log (Real.sin θ)) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * x) * (-((Real.sqrt 2 * m 0 : ℝ) : ℂ) * ((Real.sqrt π : ℂ) / 2) *
        (Complex.I * π / 2) * Complex.exp (-(Complex.I * π / 4)))‖ ≤ B x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    set A : ℝ := eulerMascheroniConstant + Real.log (2 * x) with hAdef
    have hA : A = eulerMascheroniConstant + Real.log 2 + Real.log x := by
      rw [hAdef, Real.log_mul two_ne_zero hx0.ne']; ring
    have hAnn : 0 ≤ A := by
      rw [hA]
      have := Real.one_half_lt_eulerMascheroniConstant
      have := Real.log_nonneg hx
      have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
      linarith
    set E : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) with hEdef
    have hEc : Continuous E := by simp only [E]; fun_prop
    have hEev : ∀ s, E (-s) = E s := fun s => by simp only [E, Complex.ofReal_neg, neg_sq]
    -- integrability
    have hc01 : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ∈ U := fun s hs => hIU ⟨by linarith [hs.1], hs.2⟩
    have hHc : ContinuousOn H (Set.Icc (-1) 1) := hHC.continuousOn.mono hIU
    have hHkc : ContinuousOn Hk (Set.Icc (-1) 1) := hHkC.continuousOn.mono hIU
    have iH : IntervalIntegrable (fun s => E s * (H s : ℂ)) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      exact hEc.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hHc)
    have iHk : IntervalIntegrable (fun s => E s * (Hk s : ℂ)) volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      exact hEc.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hHkc)
    have sub01 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc (-1) 1 := by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl
    have iH01 := iH.mono_set sub01
    have iHk01 := iHk.mono_set sub01
    have ilog : IntervalIntegrable (fun s => E s * (Real.log s : ℂ)) volume 0 1 := by
      have : IntervalIntegrable (fun s : ℝ => (Real.log s : ℂ)) volume 0 1 :=
        intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
          (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))).ofReal)
      exact this.continuousOn_mul hEc.continuousOn
    have ilog2 : IntervalIntegrable (fun s => E s * ((Real.log s * (H s - H 0) : ℝ) : ℂ))
        volume 0 1 := by
      have h1 : IntervalIntegrable (fun s : ℝ => Real.log s * (H s - H 0)) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).mul_continuousOn
          ((hHc.mono (by rw [Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc (by norm_num) le_rfl)).sub
            continuousOn_const)
      have h2 : IntervalIntegrable (fun s => ((Real.log s * (H s - H 0) : ℝ) : ℂ)) volume 0 1 :=
        intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp h1).ofReal)
      exact h2.continuousOn_mul hEc.continuousOn
    -- the decomposition
    have hZ : ∫ θ in (0 : ℝ)..(π / 2), Complex.exp (Complex.I * (x * Real.cos θ)) *
        ((m (sθ θ) * (A + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ) =
        Complex.exp (Complex.I * x) * ((A : ℂ) * (∫ s in (0 : ℝ)..1, E s * (H s : ℂ)) +
          (∫ s in (0 : ℝ)..1, E s * (Hk s : ℂ)) +
          2 * (H 0 : ℂ) * (∫ s in (0 : ℝ)..1, E s * (Real.log s : ℂ)) +
          2 * ∫ s in (0 : ℝ)..1, E s * ((Real.log s * (H s - H 0) : ℝ) : ℂ)) := by
      rw [subst_theta m hm.continuous x A]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (iH01.const_mul _) iHk01,
        ← intervalIntegral.integral_add ((iH01.const_mul _).add iHk01) (ilog.const_mul _),
        ← intervalIntegral.integral_add (((iH01.const_mul _).add iHk01).add (ilog.const_mul _))
          (ilog2.const_mul _), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [E, H, Hk]
      rw [show Complex.I * ((x : ℂ) * (1 - (s : ℂ) ^ 2)) =
        Complex.I * x + -(Complex.I * (1 * x)) * (s : ℂ) ^ 2 by ring, Complex.exp_add]
      push_cast
      ring
    have hJ1 := half_even (fun s => E s * (H s : ℂ)) (fun s => by simp only [hEev, hHev]) iH
    have hJ2 := half_even (fun s => E s * (Hk s : ℂ)) (fun s => by simp only [hEev, hHkev]) iHk
    have b1 := hK1 x hx0
    have b2 := hK2 x hx0
    simp only [Complex.ofReal_one] at b1 b2
    have b3 := log_main x hx
    have b4 := log_rem H (deriv H) M hM0 hHd hHdc hb1 hb2 x hx
    rw [hZ]
    simp only [E] at hJ1 hJ2 b3 b4 ⊢
    set J1 := ∫ s in (-1 : ℝ)..1, Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) * (H s : ℂ)
    set J2 := ∫ s in (-1 : ℝ)..1, Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) * (Hk s : ℂ)
    set J3 := ∫ s in (0 : ℝ)..1, Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) * (Real.log s : ℂ)
    set J4 := ∫ s in (0 : ℝ)..1, Complex.exp (-(Complex.I * (1 * x)) * (s : ℂ) ^ 2) *
      ((Real.log s * (H s - H 0) : ℝ) : ℂ)
    rw [hJ1, hJ2]
    set c1 : ℂ := ((Real.sqrt (π / 1) * H 0 : ℝ) : ℂ) * F
    set c2 : ℂ := ((Real.sqrt (π / 1) * Hk 0 : ℝ) : ℂ) * F
    set c3 : ℂ := Cl - (Real.log (Real.sqrt x) : ℂ) * ((Real.sqrt π / 2 : ℂ) * F)
    have hconst : (A : ℂ) * ((1 / 2) * c1) + (1 / 2) * c2 + 2 * (H 0 : ℂ) * c3 =
        -((Real.sqrt 2 * m 0 : ℝ) : ℂ) * ((Real.sqrt π : ℂ) / 2) * (Complex.I * π / 2) * F := by
      simp only [c1, c2, c3]
      rw [hCl, hHk0, show π / 1 = π by ring, hA, Real.log_sqrt hx0.le, ← hH0]
      push_cast
      ring
    have hid : (Real.sqrt x : ℂ) * (Complex.exp (Complex.I * x) * ((A : ℂ) * ((1 / 2) * J1) +
        (1 / 2) * J2 + 2 * (H 0 : ℂ) * J3 + 2 * J4)) -
        Complex.exp (Complex.I * x) * (-((Real.sqrt 2 * m 0 : ℝ) : ℂ) * ((Real.sqrt π : ℂ) / 2) *
          (Complex.I * π / 2) * F) =
        Complex.exp (Complex.I * x) * ((A : ℂ) * ((1 / 2) * ((Real.sqrt x : ℂ) * J1 - c1)) +
          (1 / 2) * ((Real.sqrt x : ℂ) * J2 - c2) + 2 * (H 0 : ℂ) * ((Real.sqrt x : ℂ) * J3 - c3) +
          2 * ((Real.sqrt x : ℂ) * J4)) := by
      linear_combination (Complex.exp (Complex.I * x)) * hconst
    rw [hid, norm_mul]
    have hn : ‖Complex.exp (Complex.I * x)‖ = 1 := by
      rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring]
      exact Complex.norm_exp_ofReal_mul_I x
    rw [hn, one_mul]
    have n1 : ‖(A : ℂ) * ((1 / 2) * ((Real.sqrt x : ℂ) * J1 - c1))‖ ≤ A * (K1' / 2) / Real.sqrt x := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hAnn]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
      have hb := b1.trans (div_le_div_of_nonneg_right (le_max_left K1 0) hsx.le)
      calc A * (1 / 2 * ‖(Real.sqrt x : ℂ) * J1 - c1‖) ≤ A * (1 / 2 * (K1' / Real.sqrt x)) := by
            gcongr
        _ = _ := by ring
    have n2 : ‖(1 / 2 : ℂ) * ((Real.sqrt x : ℂ) * J2 - c2)‖ ≤ (K2' / 2) / Real.sqrt x := by
      rw [norm_mul]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]
      have hb := b2.trans (div_le_div_of_nonneg_right (le_max_left K2 0) hsx.le)
      calc 1 / 2 * ‖(Real.sqrt x : ℂ) * J2 - c2‖ ≤ 1 / 2 * (K2' / Real.sqrt x) := by gcongr
        _ = _ := by ring
    have n3 : ‖2 * (H 0 : ℂ) * ((Real.sqrt x : ℂ) * J3 - c3)‖ ≤
        2 * |H 0| * ((2 * (2 + Real.log (Real.sqrt x)) + Real.log (Real.sqrt x)) / Real.sqrt x) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      gcongr
    have n4 : ‖2 * ((Real.sqrt x : ℂ) * J4)‖ ≤ 2 * (M * (5 + Real.log x) / Real.sqrt x) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsx, Complex.norm_ofNat]
      have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      calc 2 * (Real.sqrt x * ‖J4‖) ≤ 2 * (Real.sqrt x * (M * (5 + Real.log x) / x)) := by gcongr
        _ = 2 * (M * (5 + Real.log x) * (Real.sqrt x / x)) := by ring
        _ = 2 * (M * (5 + Real.log x) / Real.sqrt x) := by
          rw [show Real.sqrt x / x = 1 / Real.sqrt x by
            rw [div_eq_div_iff hx0.ne' hsx.ne']; linarith [hss]]
          ring
    calc _ ≤ ‖(A : ℂ) * ((1 / 2) * ((Real.sqrt x : ℂ) * J1 - c1))‖ +
          ‖(1 / 2 : ℂ) * ((Real.sqrt x : ℂ) * J2 - c2)‖ +
          ‖2 * (H 0 : ℂ) * ((Real.sqrt x : ℂ) * J3 - c3)‖ + ‖2 * ((Real.sqrt x : ℂ) * J4)‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (add_le_add n1 n2) n3) n4
      _ = B x := by simp only [B]; rw [hA]
  have hB : Tendsto B atTop (𝓝 0) := by
    set c1 : ℝ := (eulerMascheroniConstant + Real.log 2) * (K1' / 2) + K2' / 2 + 2 * |H 0| * 4 +
      2 * (M * 5)
    set c2 : ℝ := K1' / 2 + 2 * |H 0| * (3 / 2) + 2 * M
    have h := (tendsto_const_nhds (x := c1)).div_atTop Real.tendsto_sqrt_atTop |>.add
      ((tendsto_const_nhds (x := c2)).mul log_div_sqrt_tendsto)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [B, c1, c2]
    rw [Real.log_sqrt hx.le]
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    field_simp
    ring
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_ge_atTop 1] with x hx using hbound x hx


lemma sθ_sq_all (θ : ℝ) : 1 - sθ θ ^ 2 = Real.cos θ := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at this
  unfold sθ
  rw [mul_pow, hs2, this]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

lemma Lam_identity (x : ℝ) :
    (Complex.exp (Complex.I * x) * (-((Real.sqrt 2 * 1 : ℝ) : ℂ) * ((Real.sqrt π : ℂ) / 2) *
      (Complex.I * π / 2) * Complex.exp (-(Complex.I * π / 4)))).re * (4 / π ^ 2) =
      Real.sqrt (2 / π) * Real.sin (x - π / 4) ∧
    (Complex.I * (Complex.exp (Complex.I * x) * (-((Real.sqrt 2 * 1 : ℝ) : ℂ) *
      ((Real.sqrt π : ℂ) / 2) * (Complex.I * π / 2) * Complex.exp (-(Complex.I * π / 4))))).re *
        (4 / π ^ 2) = Real.sqrt (2 / π) * Real.cos (x - π / 4) := by
  have hp := Real.pi_pos
  have he : Complex.exp (Complex.I * x) * Complex.exp (-(Complex.I * π / 4)) =
      Complex.exp (((x - π / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hk : Real.sqrt 2 * Real.sqrt π / 4 * π * (4 / π ^ 2) = Real.sqrt (2 / π) := by
    rw [Real.sqrt_div (by norm_num)]
    have hsp : Real.sqrt π ^ 2 = π := Real.sq_sqrt hp.le
    have hsp0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp
    exact hsp
  constructor
  · have e : Complex.exp (Complex.I * x) * (-((Real.sqrt 2 * 1 : ℝ) : ℂ) * ((Real.sqrt π : ℂ) / 2) *
        (Complex.I * π / 2) * Complex.exp (-(Complex.I * π / 4))) =
        ((-(Real.sqrt 2 * Real.sqrt π / 4 * π)) : ℝ) * (Complex.I *
          Complex.exp (((x - π / 4 : ℝ) : ℂ) * Complex.I)) := by
      rw [← he]; push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
    rw [← hk]; ring
  · have e : Complex.I * (Complex.exp (Complex.I * x) * (-((Real.sqrt 2 * 1 : ℝ) : ℂ) *
        ((Real.sqrt π : ℂ) / 2) * (Complex.I * π / 2) * Complex.exp (-(Complex.I * π / 4)))) =
        ((Real.sqrt 2 * Real.sqrt π / 4 * π) : ℝ) *
          Complex.exp (((x - π / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← he]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← hk]
    ring

lemma Zint (m : ℝ → ℝ) (hm : Continuous m) (x A : ℝ) :
    IntervalIntegrable (fun θ => Complex.exp (Complex.I * (x * Real.cos θ)) *
      ((m (sθ θ) * (A + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ)) volume 0 (π / 2) := by
  have hsc : Continuous sθ := by unfold sθ; fun_prop
  have hlogsin : IntervalIntegrable (fun θ => A + 2 * Real.log (Real.sin θ)) volume 0 (π / 2) :=
    intervalIntegrable_const.add ((intervalIntegrable_log_sin (a := 0) (b := π / 2)).const_mul 2)
  have h1 : IntervalIntegrable (fun θ => m (sθ θ) * (A + 2 * Real.log (Real.sin θ))) volume 0 (π / 2) :=
    hlogsin.continuousOn_mul (hm.comp hsc).continuousOn
  have h2 : IntervalIntegrable (fun θ => ((m (sθ θ) * (A + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ))
      volume 0 (π / 2) := intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp h1).ofReal)
  exact h2.continuousOn_mul (by fun_prop)

lemma Zre (m : ℝ → ℝ) (hm : Continuous m) (x A : ℝ) (c : ℂ) :
    (c * ∫ θ in (0 : ℝ)..(π / 2), Complex.exp (Complex.I * (x * Real.cos θ)) *
      ((m (sθ θ) * (A + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ)).re =
    ∫ θ in (0 : ℝ)..(π / 2), (c * Complex.exp (Complex.I * (x * Real.cos θ))).re *
      (m (sθ θ) * (A + 2 * Real.log (Real.sin θ))) := by
  rw [← intervalIntegral.integral_const_mul]
  have := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (a := 0) (b := π / 2)
    ((Zint m hm x A).const_mul c)
  simp only [Complex.reCLM_apply] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [← mul_assoc, Complex.re_mul_ofReal]

lemma P_hasDeriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => ∫ θ in (0 : ℝ)..(π / 2), Real.cos (y * Real.cos θ) *
        (eulerMascheroniConstant + Real.log (2 * y) + 2 * Real.log (Real.sin θ)))
      (∫ θ in (0 : ℝ)..(π / 2), (-(Real.sin (x * Real.cos θ) * Real.cos θ) *
        (eulerMascheroniConstant + Real.log (2 * x) + 2 * Real.log (Real.sin θ)) +
        Real.cos (x * Real.cos θ) * (1 / x))) x := by
  set γ := eulerMascheroniConstant
  have hls : IntervalIntegrable (fun θ => Real.log (Real.sin θ)) volume 0 (π / 2) :=
    intervalIntegrable_log_sin
  have hlsm : AEStronglyMeasurable (fun θ => Real.log (Real.sin θ)) (volume.restrict (Set.uIoc 0 (π / 2))) :=
    (Real.measurable_log.comp Real.continuous_sin.measurable).aestronglyMeasurable
  set bnd : ℝ → ℝ := fun θ => (|γ| + 2 * Real.log 2 + |Real.log x| + 2 * |Real.log (Real.sin θ)|) +
    2 / x
  have hbi : IntervalIntegrable bnd volume 0 (π / 2) :=
    (intervalIntegrable_const.add (hls.abs.const_mul 2)).add intervalIntegrable_const
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y θ => Real.cos (y * Real.cos θ) *
      (γ + Real.log (2 * y) + 2 * Real.log (Real.sin θ)))
    (F' := fun y θ => -(Real.sin (y * Real.cos θ) * Real.cos θ) *
      (γ + Real.log (2 * y) + 2 * Real.log (Real.sin θ)) + Real.cos (y * Real.cos θ) * (1 / y))
    (bound := bnd) (s := Set.Ioo (x / 2) (2 * x)) (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y => ?_) ?_ ?_ ?_ hbi ?_).2
  · exact ((by fun_prop : Continuous fun θ : ℝ => Real.cos (y * Real.cos θ)).aestronglyMeasurable).mul
      (aestronglyMeasurable_const.add (hlsm.const_mul 2))
  · exact (intervalIntegrable_const.add (hls.const_mul 2)).continuousOn_mul
      (g := fun θ : ℝ => Real.cos (x * Real.cos θ)) (by fun_prop)
  · exact (((by fun_prop : Continuous fun θ : ℝ => -(Real.sin (x * Real.cos θ) * Real.cos θ)
      ).aestronglyMeasurable).mul (aestronglyMeasurable_const.add (hlsm.const_mul 2))).add
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos (x * Real.cos θ) * (1 / x)).aestronglyMeasurable)
  · refine ae_of_all _ fun θ _ y hy => ?_
    have hy0 : 0 < y := by linarith [hy.1]
    have hlogy : |Real.log (2 * y)| ≤ 2 * Real.log 2 + |Real.log x| := by
      rw [Real.log_mul two_ne_zero hy0.ne']
      have a1 : Real.log y ≤ Real.log (2 * x) := Real.log_le_log hy0 hy.2.le
      have a2 : Real.log (x / 2) ≤ Real.log y := Real.log_le_log (by linarith) hy.1.le
      rw [Real.log_mul two_ne_zero hx.ne'] at a1
      rw [Real.log_div hx.ne' two_ne_zero] at a2
      have := abs_le.mp (le_refl |Real.log x|)
      rw [abs_le]; constructor <;> cases abs_cases (Real.log x) <;> linarith
    have hiy : |1 / y| ≤ 2 / x := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ hy0 hx]; linarith [hy.1]
    simp only [bnd, Real.norm_eq_abs]
    have s1 := Real.abs_sin_le_one (y * Real.cos θ)
    have c1 := Real.abs_cos_le_one θ
    have c2 := Real.abs_cos_le_one (y * Real.cos θ)
    have hw : |γ + Real.log (2 * y) + 2 * Real.log (Real.sin θ)| ≤
        |γ| + 2 * Real.log 2 + |Real.log x| + 2 * |Real.log (Real.sin θ)| := by
      calc _ ≤ |γ| + |Real.log (2 * y)| + |2 * Real.log (Real.sin θ)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by rw [abs_mul, abs_two]; linarith
    calc |-(Real.sin (y * Real.cos θ) * Real.cos θ) *
          (γ + Real.log (2 * y) + 2 * Real.log (Real.sin θ)) + Real.cos (y * Real.cos θ) * (1 / y)|
        ≤ |-(Real.sin (y * Real.cos θ) * Real.cos θ)| *
            |γ + Real.log (2 * y) + 2 * Real.log (Real.sin θ)| +
          |Real.cos (y * Real.cos θ)| * |1 / y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (|γ| + 2 * Real.log 2 + |Real.log x| + 2 * |Real.log (Real.sin θ)|) + 1 * (2 / x) := by
          rw [abs_neg, abs_mul]
          gcongr
          · nlinarith [abs_nonneg (Real.sin (y * Real.cos θ)), abs_nonneg (Real.cos θ)]
      _ = _ := by ring
  · refine ae_of_all _ fun θ _ y hy => ?_
    have hy0 : 0 < y := by linarith [hy.1]
    have h1 := ((hasDerivAt_id y).mul_const (Real.cos θ)).cos
    have h2 : HasDerivAt (fun y => γ + Real.log (2 * y) + 2 * Real.log (Real.sin θ)) (1 / y) y := by
      have := ((hasDerivAt_id y).const_mul 2).log (by simp; exact hy0.ne')
      have := (this.const_add γ).add_const (2 * Real.log (Real.sin θ))
      refine this.congr_deriv ?_
      simp only [id]; field_simp
    have := h1.mul h2
    refine this.congr_deriv ?_
    simp only [id]; ring

theorem solution :
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * (4 / Real.pi ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos (x * Real.cos θ) * (Real.eulerMascheroniConstant + Real.log (2 * x) +
          2 * Real.log (Real.sin θ))) -
        Real.sqrt (2 / Real.pi) * Real.sin (x - Real.pi / 4)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * deriv (fun y : ℝ => 4 / Real.pi ^ 2 *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (y * Real.cos θ) *
          (Real.eulerMascheroniConstant + Real.log (2 * y) + 2 * Real.log (Real.sin θ))) x -
        Real.sqrt (2 / Real.pi) * Real.cos (x - Real.pi / 4)) Filter.atTop (nhds 0) := by
  have hp := Real.pi_pos
  have Z1 := Z_asym (fun _ => 1) contDiff_const (fun _ => rfl)
  have Zc := Z_asym (fun s => 1 - s ^ 2) (by fun_prop) (fun s => by ring)
  simp only [show (1 : ℝ) - 0 ^ 2 = 1 by norm_num] at Zc
  have hre := Complex.continuous_re.tendsto (0 : ℂ)
  simp only [Complex.zero_re] at hre
  constructor
  · have T := ((hre.comp Z1).mul_const (4 / π ^ 2))
    rw [zero_mul] at T
    refine T.congr fun x => ?_
    simp only [Function.comp, Complex.sub_re]
    rw [sub_mul, (Lam_identity x).1, Complex.re_ofReal_mul]
    have hZ := Zre (fun _ => 1) continuous_const x (eulerMascheroniConstant + Real.log (2 * x)) 1
    simp only [one_mul] at hZ ⊢
    rw [hZ]
    congr 1
    rw [show ∀ (a b : ℝ), a * b * (4 / π ^ 2) = a * (4 / π ^ 2 * b) from fun a b => by ring]
    congr 2
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show Complex.I * ((x : ℂ) * (Real.cos θ : ℂ)) = ((x * Real.cos θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  · have Zc' := Zc.const_mul Complex.I
    rw [mul_zero] at Zc'
    have T0 := ((hre.comp Zc').mul_const (4 / π ^ 2))
    rw [zero_mul] at T0
    -- the extra term `cos(x cos θ)/x` is `O(x^{-1/2})`
    have Tsmall : Tendsto (fun x : ℝ => Real.sqrt x * (4 / π ^ 2 *
        ∫ θ in (0 : ℝ)..(π / 2), Real.cos (x * Real.cos θ) * (1 / x))) atTop (𝓝 0) := by
      have hb : Tendsto (fun x : ℝ => (4 / π ^ 2 * (π / 2)) / Real.sqrt x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_gt_atTop 0] with x hx
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hI : ‖∫ θ in (0 : ℝ)..(π / 2), Real.cos (x * Real.cos θ) * (1 / x)‖ ≤ 1 / x * |π / 2 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / x)]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
      rw [sub_zero, abs_of_pos (by positivity)] at hI
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hsx, abs_of_pos (by positivity)]
      have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc Real.sqrt x * (4 / π ^ 2 * |∫ θ in (0 : ℝ)..(π / 2), Real.cos (x * Real.cos θ) * (1 / x)|)
          ≤ Real.sqrt x * (4 / π ^ 2 * (1 / x * (π / 2))) := by
            rw [← Real.norm_eq_abs]; gcongr
        _ = (4 / π ^ 2 * (π / 2)) / Real.sqrt x := by
            have hss2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
            field_simp; linear_combination hss2
    have T := T0.add Tsmall
    rw [add_zero] at T
    refine T.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [(P_hasDeriv x hx).const_mul (4 / π ^ 2) |>.deriv]
    simp only [Function.comp, mul_sub, Complex.sub_re]
    rw [sub_mul, (Lam_identity x).2]
    rw [show Complex.I * ((Real.sqrt x : ℂ) * ∫ θ in (0 : ℝ)..(π / 2),
        Complex.exp (Complex.I * (x * Real.cos θ)) * (((1 - sθ θ ^ 2) *
          ((eulerMascheroniConstant + Real.log (2 * x)) + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ)) =
        (Real.sqrt x : ℂ) * (Complex.I * ∫ θ in (0 : ℝ)..(π / 2),
        Complex.exp (Complex.I * (x * Real.cos θ)) * (((1 - sθ θ ^ 2) *
          ((eulerMascheroniConstant + Real.log (2 * x)) + 2 * Real.log (Real.sin θ)) : ℝ) : ℂ)) by ring]
    rw [Complex.re_ofReal_mul, Zre (fun s => 1 - s ^ 2) (by fun_prop) x _ Complex.I]
    have hsplit : ∫ θ in (0 : ℝ)..(π / 2), (-(Real.sin (x * Real.cos θ) * Real.cos θ) *
          (eulerMascheroniConstant + Real.log (2 * x) + 2 * Real.log (Real.sin θ)) +
          Real.cos (x * Real.cos θ) * (1 / x)) =
        (∫ θ in (0 : ℝ)..(π / 2), (Complex.I * Complex.exp (Complex.I * (x * Real.cos θ))).re *
          ((1 - sθ θ ^ 2) * ((eulerMascheroniConstant + Real.log (2 * x)) +
            2 * Real.log (Real.sin θ)))) +
        ∫ θ in (0 : ℝ)..(π / 2), Real.cos (x * Real.cos θ) * (1 / x) := by
      rw [← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [sθ_sq_all, show Complex.I * ((x : ℂ) * (Real.cos θ : ℂ)) =
          ((x * Real.cos θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_im, Complex.mul_im]
        ring
      · have := Zint (fun s => 1 - s ^ 2) (by fun_prop) x (eulerMascheroniConstant + Real.log (2 * x))
        have h2 := (this.const_mul Complex.I)
        have h3 := intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp h2).re)
        refine h3.congr (fun θ _ => ?_)
        simp only [← mul_assoc]
        rw [RCLike.re_to_complex, Complex.re_mul_ofReal]
        ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hsplit]
    ring
