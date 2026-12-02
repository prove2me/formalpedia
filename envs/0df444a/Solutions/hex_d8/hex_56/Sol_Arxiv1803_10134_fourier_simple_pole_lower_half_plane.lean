-- Prove2me | solution 1 for Arxiv1803_10134.fourier_simple_pole_lower_half_plane
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-01T20:51:18.36215+00:00
-- url     : https://prove2.me/submissions/125c07c8-a098-493d-93d9-a6c714c61081

import Mathlib

open Complex MeasureTheory Filter Topology Real
open scoped FourierTransform RealInnerProductSpace

private lemma integrable_inv_sq_add_sq (b : ℝ) (hb : 0 < b) :
    Integrable (fun u : ℝ => (u ^ 2 + b ^ 2)⁻¹) volume := by
  have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have h2 := h1.comp_div hb.ne'
  have h3 := h2.const_mul (b ^ 2)⁻¹
  refine h3.congr (Filter.Eventually.of_forall fun u => ?_)
  field_simp [hb.ne']
  ring

private lemma integral_cos_div_sq_add_sq (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    ∫ u : ℝ, (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2) = Real.pi * Real.exp (-b * t) := by
  let f : ℝ → ℂ := fun x => ((Real.exp (-b * |x|) : ℝ) : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hf_int_Ioi : IntegrableOn (fun x : ℝ => ((Real.exp (-b * x) : ℝ) : ℂ)) (Set.Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (show -b < 0 by linarith) 0
    exact Complex.ofRealCLM.integrable_comp h
  have hf_int_Iic : IntegrableOn (fun x : ℝ => ((Real.exp (b * x) : ℝ) : ℂ)) (Set.Iic 0) volume := by
    have h := integrableOn_exp_mul_Iic (show 0 < b by linarith) 0
    exact Complex.ofRealCLM.integrable_comp h
  have hf_int : Integrable f volume := by
    have h1 : IntegrableOn f (Set.Ioi 0) volume := by
      refine hf_int_Ioi.congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [f, abs_of_pos (Set.mem_Ioi.mp hx)]
    have h2 : IntegrableOn f (Set.Iic 0) volume := by
      refine hf_int_Iic.congr_fun (fun x hx => ?_) measurableSet_Iic
      simp only [f, abs_of_nonpos (Set.mem_Iic.mp hx)]
      congr 2; ring
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact h2.union h1
  have hFf : ∀ w : ℝ, (𝓕 f) w =
      (((2 * b) / (b ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hIoi_eval : ∫ x in Set.Ioi (0 : ℝ),
        cexp (((( -2 * Real.pi * x * w : ℝ) : ℂ) * I)) • f x =
        1 / ((b : ℂ) + I * ((2 * Real.pi * w : ℝ) : ℂ)) := by
      have hre : (-(b : ℂ) - I * ((2 * Real.pi * w : ℝ) : ℂ)).re < 0 := by simp; linarith
      have h := integral_exp_mul_complex_Ioi hre 0
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
      have hcongr : ∫ x in Set.Ioi (0 : ℝ), cexp (((( -2 * Real.pi * x * w : ℝ) : ℂ) * I)) • f x =
          ∫ x in Set.Ioi (0 : ℝ), cexp ((-(b : ℂ) - I * ((2 * Real.pi * w : ℝ) : ℂ)) * (x : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        simp only [f, abs_of_pos (Set.mem_Ioi.mp hx), smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hcongr, h]
      have hne : (b : ℂ) + I * ((2 * Real.pi * w : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have := congr_arg Complex.re h0
        simp at this
        linarith
      have hne' : -(b : ℂ) - I * ((2 * Real.pi * w : ℝ) : ℂ) ≠ 0 := by
        intro h0
        apply hne
        linear_combination -h0
      field_simp [hne, hne']
      ring
    have hIic_eval : ∫ x in Set.Iic (0 : ℝ),
        cexp (((( -2 * Real.pi * x * w : ℝ) : ℂ) * I)) • f x =
        1 / ((b : ℂ) - I * ((2 * Real.pi * w : ℝ) : ℂ)) := by
      have hre : 0 < ((b : ℂ) - I * ((2 * Real.pi * w : ℝ) : ℂ)).re := by simp; linarith
      have h := integral_exp_mul_complex_Iic hre 0
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
      have hcongr : ∫ x in Set.Iic (0 : ℝ), cexp (((( -2 * Real.pi * x * w : ℝ) : ℂ) * I)) • f x =
          ∫ x in Set.Iic (0 : ℝ), cexp (((b : ℂ) - I * ((2 * Real.pi * w : ℝ) : ℂ)) * (x : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Iic fun x hx => ?_
        simp only [f, abs_of_nonpos (Set.mem_Iic.mp hx), smul_eq_mul,
          Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hcongr, h]
    have hint_all : Integrable (fun x : ℝ => cexp (((( -2 * Real.pi * x * w : ℝ) : ℂ) * I)) • f x) volume := by
      refine hf_int.mono ?_ ?_
      · exact Continuous.aestronglyMeasurable (by fun_prop)
      · filter_upwards with x
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsplit : ∫ x : ℝ, cexp (((( -2 * Real.pi * x * w : ℝ) : ℂ) * I)) • f x =
        (∫ x in Set.Iic (0 : ℝ), cexp (((( -2 * Real.pi * x * w : ℝ) : ℂ) * I)) • f x) +
        (∫ x in Set.Ioi (0 : ℝ), cexp (((( -2 * Real.pi * x * w : ℝ) : ℂ) * I)) • f x) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    rw [hsplit, hIic_eval, hIoi_eval]
    have h1 : (b : ℂ) + I * (2 * (Real.pi : ℂ) * (w : ℂ)) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have h2 : (b : ℂ) - I * (2 * (Real.pi : ℂ) * (w : ℂ)) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have h3 : (b : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 ≠ 0 := by
      exact_mod_cast (show b ^ 2 + (2 * Real.pi * w) ^ 2 ≠ 0 by positivity)
    push_cast
    rw [div_add_div _ _ h2 h1]
    have hmul : ((b : ℂ) - I * (2 * (Real.pi : ℂ) * (w : ℂ))) *
        ((b : ℂ) + I * (2 * (Real.pi : ℂ) * (w : ℂ))) =
        (b : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hmul]
    field_simp [h3]
    ring
  have hFf_int : Integrable (𝓕 f) volume := by
    have hEq : 𝓕 f = fun w : ℝ => (((2 * b) / (b ^ 2 + (2 * Real.pi * w) ^ 2) : ℝ) : ℂ) :=
      funext hFf
    rw [hEq]
    have hbase := (integrable_inv_sq_add_sq b hb).comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
    have hreal : Integrable (fun w : ℝ => (2 * b) / (b ^ 2 + (2 * Real.pi * w) ^ 2)) volume := by
      refine (hbase.const_mul (2 * b)).congr (Filter.Eventually.of_forall fun w => ?_)
      simp only [div_eq_mul_inv, add_comm]
    exact Complex.ofRealCLM.integrable_comp hreal
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) t
  rw [Real.fourierInv_eq'] at hinv
  have hchange : ∫ w : ℝ, cexp (((2 * Real.pi * ⟪w, t⟫ : ℝ) : ℂ) * I) • (𝓕 f) w =
      ((Real.pi : ℝ) : ℂ)⁻¹ * ∫ u : ℝ, cexp (I * ((u * t : ℝ) : ℂ)) * (((b / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
    have h1 : ∫ w : ℝ, cexp (((2 * Real.pi * ⟪w, t⟫ : ℝ) : ℂ) * I) • (𝓕 f) w =
        ∫ w : ℝ, (fun u : ℝ => ((Real.pi : ℝ) : ℂ)⁻¹ * (cexp (I * ((u * t : ℝ) : ℂ)) *
          (((b / (u ^ 2 + b ^ 2) : ℝ) : ℂ)))) (2 * Real.pi * w) * (2 * Real.pi) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [hFf w]
      simp only [smul_eq_mul, real_inner_comm, RCLike.inner_apply, conj_trivial]
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hdenC : (b : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * (w : ℂ)) ^ 2 ≠ 0 := by
        exact_mod_cast (show b ^ 2 + (2 * Real.pi * w) ^ 2 ≠ 0 by positivity)
      have hexp : ((2 * Real.pi * (t * w) : ℝ) : ℂ) * I = I * ((2 * Real.pi * w * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp]
      push_cast
      field_simp [hpiC, hdenC]
      ring
    rw [h1, integral_mul_const]
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ => ((Real.pi : ℝ) : ℂ)⁻¹ * (cexp (I * ((u * t : ℝ) : ℂ)) * (((b / (u ^ 2 + b ^ 2) : ℝ) : ℂ))))
      (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hsub
    dsimp only at hsub ⊢
    rw [hsub, Complex.real_smul, integral_const_mul]
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (((Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, cexp (I * ((u * t : ℝ) : ℂ)) * (((b / (u ^ 2 + b ^ 2) : ℝ) : ℂ))) * (2 * (Real.pi : ℂ)) =
        ((Real.pi : ℝ) : ℂ)⁻¹ * ∫ u : ℝ, cexp (I * ((u * t : ℝ) : ℂ)) * (((b / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
      have hinv2 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) = 1 := by
        rw [Complex.ofReal_inv]; push_cast
        exact inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      linear_combination ((((Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u : ℝ, cexp (I * ((u * t : ℝ) : ℂ)) * (((b / (u ^ 2 + b ^ 2) : ℝ) : ℂ))) * hinv2)
    exact this
  rw [hchange] at hinv
  have hre := congr_arg Complex.re hinv
  have hdom : Integrable (fun u : ℝ => cexp (I * ((u * t : ℝ) : ℂ)) * (((b / (u ^ 2 + b ^ 2) : ℝ) : ℂ))) volume := by
    refine ((integrable_inv_sq_add_sq b hb).const_mul b).mono ?_ ?_
    · exact Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop)
        (Complex.continuous_ofReal.comp (Continuous.div continuous_const (by fun_prop) (fun u => by positivity))))
    · filter_upwards with u
      rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  have hre_int : (∫ u : ℝ, cexp (I * ((u * t : ℝ) : ℂ)) * (((b / (u ^ 2 + b ^ 2) : ℝ) : ℂ))).re =
      ∫ u : ℝ, (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hdom]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, mul_comm I, Complex.exp_ofReal_mul_I_re]
    ring
  simp only [f, abs_of_nonneg ht, Complex.ofReal_re] at hre
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, hre_int] at hre
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hre
  rw [← neg_mul] at hre
  exact hre

private lemma integral_sq_sub_sq_cos_div (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    ∫ u : ℝ, ((b ^ 2 - u ^ 2) / (u ^ 2 + b ^ 2) ^ 2) * Real.cos (u * t) =
      Real.pi * t * Real.exp (-b * t) := by
  let F : ℝ → ℝ → ℝ := fun x u => (x * Real.cos (u * t)) / (u ^ 2 + x ^ 2)
  let F' : ℝ → ℝ → ℝ := fun x u => ((u ^ 2 - x ^ 2) / (u ^ 2 + x ^ 2) ^ 2) * Real.cos (u * t)
  let bound : ℝ → ℝ := fun u => (u ^ 2 + (b / 2) ^ 2)⁻¹
  have hbound_int : Integrable bound volume := integrable_inv_sq_add_sq (b / 2) (by linarith)
  have hball_pos : ∀ x ∈ Metric.ball b (b / 2), b / 2 < x := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    linarith
  have hderiv : HasDerivAt (fun x => ∫ u : ℝ, F x u) (∫ u : ℝ, F' b u) b := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball b (b / 2))
      (Metric.ball_mem_nhds b (by linarith)) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · filter_upwards [Metric.ball_mem_nhds b (show (0 : ℝ) < b / 2 by linarith)] with x hx
      have hxpos : 0 < x := lt_trans (by linarith) (hball_pos x hx)
      exact (Continuous.aestronglyMeasurable (by
        refine Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity)))
    · refine ((integrable_inv_sq_add_sq b hb).const_mul b).mono ?_ ?_
      · exact Continuous.aestronglyMeasurable (by
          refine Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))
      · filter_upwards with u
        simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hb,
          abs_of_pos (show 0 < u ^ 2 + b ^ 2 by positivity),
          abs_of_nonneg (show 0 ≤ b * (u ^ 2 + b ^ 2)⁻¹ by positivity)]
        rw [div_eq_mul_inv, mul_assoc]
        have hcos : |Real.cos (u * t)| ≤ 1 := Real.abs_cos_le_one _
        calc b * (|Real.cos (u * t)| * (u ^ 2 + b ^ 2)⁻¹)
            ≤ b * (1 * (u ^ 2 + b ^ 2)⁻¹) := by gcongr
          _ = b * (u ^ 2 + b ^ 2)⁻¹ := by ring
    · exact Continuous.aestronglyMeasurable (by
        refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))
          (by fun_prop))
    · filter_upwards with u
      intro x hx
      have hxgt : b / 2 < x := hball_pos x hx
      have hxpos : 0 < x := lt_trans (by linarith) hxgt
      simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (show 0 < (u ^ 2 + x ^ 2) ^ 2 by positivity)]
      have hcos : |Real.cos (u * t)| ≤ 1 := Real.abs_cos_le_one _
      have hnum : |u ^ 2 - x ^ 2| ≤ u ^ 2 + x ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith
      have hden : u ^ 2 + (b / 2) ^ 2 ≤ u ^ 2 + x ^ 2 := by nlinarith
      calc |u ^ 2 - x ^ 2| / (u ^ 2 + x ^ 2) ^ 2 * |Real.cos (u * t)|
          ≤ (u ^ 2 + x ^ 2) / (u ^ 2 + x ^ 2) ^ 2 * 1 := by gcongr
        _ = (u ^ 2 + x ^ 2)⁻¹ := by
            have hpos : u ^ 2 + x ^ 2 ≠ 0 := by positivity
            field_simp [hpos]
        _ ≤ (u ^ 2 + (b / 2) ^ 2)⁻¹ := by
            exact inv_anti₀ (by positivity) hden
    · filter_upwards with u
      intro x hx
      have hxpos : 0 < x := lt_trans (by linarith) (hball_pos x hx)
      have hnum : HasDerivAt (fun y : ℝ => y * Real.cos (u * t)) (1 * Real.cos (u * t)) x :=
        (hasDerivAt_id' x).mul_const _
      have hden : HasDerivAt (fun y : ℝ => u ^ 2 + y ^ 2) (0 + 2 * x ^ 1) x :=
        (hasDerivAt_const x (u ^ 2)).add (hasDerivAt_pow 2 x)
      have hq := hnum.div hden (by positivity)
      exact hq.congr_deriv (by ring)
  have heq : (fun x => ∫ u : ℝ, F x u) =ᶠ[𝓝 b] (fun x => Real.pi * Real.exp (-x * t)) := by
    filter_upwards [Ioi_mem_nhds hb] with x hx
    exact integral_cos_div_sq_add_sq x t hx ht
  have hderiv_rhs : HasDerivAt (fun x => Real.pi * Real.exp (-x * t)) (-Real.pi * t * Real.exp (-b * t)) b := by
    have h1 : HasDerivAt (fun x : ℝ => -x * t) (-1 * t) b := (hasDerivAt_id' b).neg.mul_const t
    have h2 := (h1.exp).const_mul Real.pi
    exact h2.congr_deriv (by ring)
  have hderiv_eq : HasDerivAt (fun x => ∫ u : ℝ, F x u) (-Real.pi * t * Real.exp (-b * t)) b :=
    hderiv_rhs.congr_of_eventuallyEq heq
  have hval : ∫ u : ℝ, F' b u = -Real.pi * t * Real.exp (-b * t) := hderiv.unique hderiv_eq
  have hneg : ∫ u : ℝ, ((b ^ 2 - u ^ 2) / (u ^ 2 + b ^ 2) ^ 2) * Real.cos (u * t) =
      -(∫ u : ℝ, F' b u) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp [F']
    ring
  rw [hneg, hval]
  ring

private lemma tendsto_integral_sin_u_div (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    Tendsto (fun T : ℝ => ∫ u in (-T)..T, (u * Real.sin (u * t)) / (u ^ 2 + b ^ 2))
      atTop (𝓝 (Real.pi * Real.exp (-b * t))) := by
  have hint_ibp : Integrable (fun u : ℝ => ((b ^ 2 - u ^ 2) / (u ^ 2 + b ^ 2) ^ 2) * Real.cos (u * t)) volume := by
    refine (integrable_inv_sq_add_sq b hb).mono ?_ ?_
    · exact Continuous.aestronglyMeasurable (by
        refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))
          (by fun_prop))
    · filter_upwards with u
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul, abs_div,
        abs_of_pos (show 0 < (u ^ 2 + b ^ 2) ^ 2 by positivity)]
      have hcos : |Real.cos (u * t)| ≤ 1 := Real.abs_cos_le_one _
      have hnum : |b ^ 2 - u ^ 2| ≤ u ^ 2 + b ^ 2 := by rw [abs_le]; constructor <;> nlinarith
      calc |b ^ 2 - u ^ 2| / (u ^ 2 + b ^ 2) ^ 2 * |Real.cos (u * t)|
          ≤ (u ^ 2 + b ^ 2) / (u ^ 2 + b ^ 2) ^ 2 * 1 := by gcongr
        _ = (u ^ 2 + b ^ 2)⁻¹ := by
            have hpos : u ^ 2 + b ^ 2 ≠ 0 := by positivity
            field_simp [hpos]
  have hlim_int : Tendsto (fun T : ℝ =>
      t⁻¹ * ∫ u in (-T)..T, ((b ^ 2 - u ^ 2) / (u ^ 2 + b ^ 2) ^ 2) * Real.cos (u * t))
      atTop (𝓝 (Real.pi * Real.exp (-b * t))) := by
    have h := (intervalIntegral_tendsto_integral hint_ibp tendsto_neg_atTop_atBot tendsto_id).const_mul t⁻¹
    rw [integral_sq_sub_sq_cos_div b t hb ht.le] at h
    have hsimp : t⁻¹ * (Real.pi * t * Real.exp (-b * t)) = Real.pi * Real.exp (-b * t) := by
      field_simp [ht.ne']
    rwa [hsimp] at h
  have hlim_bdy : Tendsto (fun T : ℝ =>
      -2 * T * Real.cos (T * t) / (t * (T ^ 2 + b ^ 2))) atTop (𝓝 0) := by
    have hdom : Tendsto (fun T : ℝ => 2 / (t * T)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => t * T) atTop atTop :=
        Filter.Tendsto.const_mul_atTop ht tendsto_id
      have h2 := (tendsto_inv_atTop_zero.comp h1).const_mul 2
      rw [mul_zero] at h2
      exact h2.congr fun T => by simp [div_eq_mul_inv]
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hT, abs_of_pos (show 0 < t * (T ^ 2 + b ^ 2) by positivity)]
    have hcos : |Real.cos (T * t)| ≤ 1 := Real.abs_cos_le_one _
    have hsq : T ^ 2 ≤ T ^ 2 + b ^ 2 := by nlinarith
    calc 2 * T * |Real.cos (T * t)| / (t * (T ^ 2 + b ^ 2))
        ≤ 2 * T * 1 / (t * T ^ 2) := by gcongr
      _ = 2 / (t * T) := by field_simp [ht.ne', hT.ne']
  have htot := hlim_bdy.add hlim_int
  rw [zero_add] at htot
  refine htot.congr fun T => ?_
  let ufun : ℝ → ℝ := fun u => u / (u ^ 2 + b ^ 2)
  let ufun' : ℝ → ℝ := fun u => (b ^ 2 - u ^ 2) / (u ^ 2 + b ^ 2) ^ 2
  let vfun : ℝ → ℝ := fun u => -Real.cos (u * t) / t
  let vfun' : ℝ → ℝ := fun u => Real.sin (u * t)
  have hu_deriv : ∀ x ∈ Set.uIcc (-T) T, HasDerivAt ufun (ufun' x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2) (2 * x ^ 1 + 0) x :=
      (hasDerivAt_pow 2 x).add (hasDerivAt_const x (b ^ 2))
    exact ((hasDerivAt_id' x).div h1 (by positivity)).congr_deriv (by dsimp [ufun']; ring)
  have hv_deriv : ∀ x ∈ Set.uIcc (-T) T, HasDerivAt vfun (vfun' x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => y * t) (1 * t) x := (hasDerivAt_id' x).mul_const t
    have h2 := ((Real.hasDerivAt_cos (x * t)).comp x h1).neg.div_const t
    exact h2.congr_deriv (by dsimp [vfun']; field_simp [ht.ne'])
  have hu'_int : IntervalIntegrable ufun' volume (-T) T :=
    (Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity)).intervalIntegrable _ _
  have hv'_int : IntervalIntegrable vfun' volume (-T) T :=
    (by fun_prop : Continuous vfun').intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hlhs : ∫ u in (-T)..T, ufun u * vfun' u =
      ∫ u in (-T)..T, (u * Real.sin (u * t)) / (u ^ 2 + b ^ 2) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [ufun, vfun']
    ring
  have hrhs_bdy : ufun T * vfun T - ufun (-T) * vfun (-T) =
      -2 * T * Real.cos (T * t) / (t * (T ^ 2 + b ^ 2)) := by
    dsimp [ufun, vfun]
    rw [neg_mul, Real.cos_neg]
    have hden : T ^ 2 + b ^ 2 ≠ 0 := by positivity
    field_simp [ht.ne', hden]
    ring
  have hrhs_int : -∫ u in (-T)..T, ufun' u * vfun u =
      t⁻¹ * ∫ u in (-T)..T, ((b ^ 2 - u ^ 2) / (u ^ 2 + b ^ 2) ^ 2) * Real.cos (u * t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [ufun', vfun]
    field_simp [ht.ne']
  rw [← hlhs, hibp, hrhs_bdy, sub_eq_add_neg, hrhs_int]

private lemma tendsto_fourier_pole_centered (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    Tendsto (fun T : ℝ =>
        ∫ u in (-T)..T, cexp (-(I * (u : ℂ) * (t : ℂ))) / ((u : ℂ) + I * (b : ℂ)))
      atTop (𝓝 (-2 * Real.pi * I * cexp (-((b : ℂ) * (t : ℂ))))) := by
  have hcos_int : Integrable (fun u : ℝ => (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2)) volume := by
    refine ((integrable_inv_sq_add_sq b hb).const_mul b).mono ?_ ?_
    · exact Continuous.aestronglyMeasurable (by
        refine Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))
    · filter_upwards with u
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_div, abs_mul,
        abs_of_pos hb, abs_of_pos (show 0 < u ^ 2 + b ^ 2 by positivity), div_eq_mul_inv, mul_assoc]
      have hcos : |Real.cos (u * t)| ≤ 1 := Real.abs_cos_le_one _
      calc b * (|Real.cos (u * t)| * (u ^ 2 + b ^ 2)⁻¹)
          ≤ b * (1 * (u ^ 2 + b ^ 2)⁻¹) := by gcongr
        _ = b * (u ^ 2 + b ^ 2)⁻¹ := by ring
  have hcos_lim : Tendsto (fun T : ℝ => ∫ u in (-T)..T, (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2))
      atTop (𝓝 (Real.pi * Real.exp (-b * t))) := by
    have h := intervalIntegral_tendsto_integral hcos_int tendsto_neg_atTop_atBot tendsto_id
    rwa [integral_cos_div_sq_add_sq b t hb ht.le] at h
  have hsin_lim := tendsto_integral_sin_u_div b t hb ht
  have hsum_lim : Tendsto (fun T : ℝ =>
      -I * (((∫ u in (-T)..T, (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2)) +
        (∫ u in (-T)..T, (u * Real.sin (u * t)) / (u ^ 2 + b ^ 2)) : ℝ) : ℂ))
      atTop (𝓝 (-2 * Real.pi * I * cexp (-((b : ℂ) * (t : ℂ))))) := by
    have hreal : Tendsto (fun T : ℝ =>
        (∫ u in (-T)..T, (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2)) +
        (∫ u in (-T)..T, (u * Real.sin (u * t)) / (u ^ 2 + b ^ 2)))
        atTop (𝓝 (2 * Real.pi * Real.exp (-b * t))) := by
      have := hcos_lim.add hsin_lim
      convert this using 1
      ring
    have hC : Tendsto (fun T : ℝ =>
        -I * (((∫ u in (-T)..T, (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2)) +
          (∫ u in (-T)..T, (u * Real.sin (u * t)) / (u ^ 2 + b ^ 2)) : ℝ) : ℂ))
        atTop (𝓝 (-I * (((2 * Real.pi * Real.exp (-b * t) : ℝ) : ℂ)))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul (-I)
    have hlim_eq : -I * (((2 * Real.pi * Real.exp (-b * t) : ℝ) : ℂ)) =
        -2 * Real.pi * I * cexp (-((b : ℂ) * (t : ℂ))) := by
      push_cast
      rw [neg_mul]
      ring
    rwa [hlim_eq] at hC
  refine hsum_lim.congr fun T => ?_
  have hdecomp : ∀ u : ℝ,
      cexp (-(I * (u : ℂ) * (t : ℂ))) / ((u : ℂ) + I * (b : ℂ)) =
        ((((u * Real.cos (u * t) - b * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) +
        (-I) * ((((b * Real.cos (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ) +
          (((u * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
    intro u
    have hden_ne : (u : ℂ) + I * (b : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.im h0; simp at this; linarith
    have hsq_ne : (u : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show u ^ 2 + b ^ 2 ≠ 0 by positivity)
    have hexp : cexp (-(I * (u : ℂ) * (t : ℂ))) = (Real.cos (u * t) : ℂ) - I * (Real.sin (u * t) : ℂ) := by
      have : -(I * (u : ℂ) * (t : ℂ)) = ((-(u * t) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hexp]
    push_cast
    field_simp [hden_ne, hsq_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hodd_zero : ∫ u in (-T)..T, (u * Real.cos (u * t) - b * Real.sin (u * t)) / (u ^ 2 + b ^ 2) = 0 := by
    let g : ℝ → ℝ := fun u => (u * Real.cos (u * t) - b * Real.sin (u * t)) / (u ^ 2 + b ^ 2)
    have hneg : ∫ u in (-T)..T, g (-u) = ∫ u in (-T)..T, g u := by
      have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) g
      rwa [neg_neg] at h
    have hg_odd : ∀ u, g (-u) = -g u := by
      intro u; dsimp [g]; simp only [neg_mul, Real.cos_neg, Real.sin_neg]; ring
    have h1 : ∫ u in (-T)..T, g (-u) = -(∫ u in (-T)..T, g u) := by
      simp_rw [hg_odd, intervalIntegral.integral_neg]
    linarith
  have hc1 : IntervalIntegrable (fun u : ℝ =>
      (((u * Real.cos (u * t) - b * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) volume (-T) T :=
    (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun u : ℝ =>
      (((b * Real.cos (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) volume (-T) T :=
    (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun u : ℝ =>
      (((u * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) volume (-T) T :=
    (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity))).intervalIntegrable _ _
  calc -I * (((∫ u in (-T)..T, (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2)) +
        (∫ u in (-T)..T, (u * Real.sin (u * t)) / (u ^ 2 + b ^ 2)) : ℝ) : ℂ)
      = ((∫ u in (-T)..T, (u * Real.cos (u * t) - b * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ) +
        (-I) * (((∫ u in (-T)..T, (b * Real.cos (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ) +
          ((∫ u in (-T)..T, (u * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
          rw [hodd_zero]; push_cast; ring
    _ = (∫ u in (-T)..T, (((u * Real.cos (u * t) - b * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) +
        (-I) * ((∫ u in (-T)..T, (((b * Real.cos (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) +
          (∫ u in (-T)..T, (((u * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ))) := by
          simp_rw [intervalIntegral.integral_ofReal]
    _ = ∫ u in (-T)..T, ((((u * Real.cos (u * t) - b * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) +
        (-I) * ((((b * Real.cos (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ) +
          (((u * Real.sin (u * t)) / (u ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
          rw [← intervalIntegral.integral_add hc2 hc3, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add hc1 ((hc2.add hc3).const_mul (-I))]
    _ = ∫ u in (-T)..T, cexp (-(I * (u : ℂ) * (t : ℂ))) / ((u : ℂ) + I * (b : ℂ)) := by
          refine intervalIntegral.integral_congr fun u _ => (hdecomp u).symm

theorem solution (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    Tendsto (fun T : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ om in (-T)..T, cexp (-(I * (om : ℂ) * (t : ℂ))) /
          (((om - a : ℝ) : ℂ) + I * (b : ℂ)))
      atTop (𝓝 (-I * cexp (-(I * (a : ℂ) * (t : ℂ)) - (b : ℂ) * (t : ℂ)))) := by
  let g : ℝ → ℂ := fun u => cexp (-(I * (u : ℂ) * (t : ℂ))) / ((u : ℂ) + I * (b : ℂ))
  have hg_cont : Continuous g := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
    intro h0; have := congr_arg Complex.im h0; simp at this; linarith
  have htail_left : Tendsto (fun T : ℝ => ∫ u in (-T - a)..(-T), g u) atTop (𝓝 0) := by
    have hdom : Tendsto (fun T : ℝ => |a| / (T - |a|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => T - |a|) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-|a|) tendsto_id
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul |a|
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_gt_atTop (|a| + 1)] with T hT
    have hTpos : 0 < T - |a| := by linarith
    have hbd : ∀ u ∈ Set.uIoc (-T - a) (-T), ‖g u‖ ≤ (T - |a|)⁻¹ := by
      intro u hu
      have huIcc : u ∈ Set.uIcc (-T - a) (-T) := Set.uIoc_subset_uIcc hu
      rw [Set.mem_uIcc] at huIcc
      have habs : T - |a| ≤ |u| := by
        rcases huIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : u ≤ -(T - |a|) := by linarith [neg_abs_le a, le_abs_self a]
          have : T - |a| ≤ -u := by linarith
          exact this.trans (neg_le_abs u)
        · have : u ≤ -(T - |a|) := by linarith [neg_abs_le a, le_abs_self a]
          have : T - |a| ≤ -u := by linarith
          exact this.trans (neg_le_abs u)
      dsimp [g]
      rw [norm_div]
      have hexp : ‖cexp (-(I * (u : ℂ) * (t : ℂ)))‖ = 1 := by
        have : -(I * (u : ℂ) * (t : ℂ)) = ((-(u * t) : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp]
      have hden : |u| ≤ ‖(u : ℂ) + I * (b : ℂ)‖ := by
        have := Complex.abs_re_le_norm ((u : ℂ) + I * (b : ℂ))
        simpa using this
      simpa [one_div] using one_div_le_one_div_of_le hTpos (habs.trans hden)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |(-T) - (-T - a)| = |a| := by ring_nf
    rw [hlen] at hint_le
    simpa [div_eq_mul_inv, mul_comm] using hint_le
  have htail_right : Tendsto (fun T : ℝ => ∫ u in T..(T - a), g u) atTop (𝓝 0) := by
    have hdom : Tendsto (fun T : ℝ => |a| / (T - |a|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun T : ℝ => T - |a|) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-|a|) tendsto_id
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul |a|
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_gt_atTop (|a| + 1)] with T hT
    have hTpos : 0 < T - |a| := by linarith
    have hbd : ∀ u ∈ Set.uIoc T (T - a), ‖g u‖ ≤ (T - |a|)⁻¹ := by
      intro u hu
      have huIcc : u ∈ Set.uIcc T (T - a) := Set.uIoc_subset_uIcc hu
      rw [Set.mem_uIcc] at huIcc
      have habs : T - |a| ≤ |u| := by
        rcases huIcc with ⟨h1, _⟩ | ⟨h1, _⟩
        · have : T - |a| ≤ u := by linarith [abs_nonneg a]
          exact this.trans (le_abs_self u)
        · have : T - |a| ≤ u := by linarith [le_abs_self a]
          exact this.trans (le_abs_self u)
      dsimp [g]
      rw [norm_div]
      have hexp : ‖cexp (-(I * (u : ℂ) * (t : ℂ)))‖ = 1 := by
        have : -(I * (u : ℂ) * (t : ℂ)) = ((-(u * t) : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp]
      have hden : |u| ≤ ‖(u : ℂ) + I * (b : ℂ)‖ := by
        have := Complex.abs_re_le_norm ((u : ℂ) + I * (b : ℂ))
        simpa using this
      simpa [one_div] using one_div_le_one_div_of_le hTpos (habs.trans hden)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |(T - a) - T| = |a| := by ring_nf; exact abs_neg a
    rw [hlen] at hint_le
    simpa [div_eq_mul_inv, mul_comm] using hint_le
  have hshifted : Tendsto (fun T : ℝ => ∫ u in (-T - a)..(T - a), g u)
      atTop (𝓝 (-2 * Real.pi * I * cexp (-((b : ℂ) * (t : ℂ))))) := by
    have hcomb := ((htail_left.add (tendsto_fourier_pole_centered b t hb ht)).add htail_right)
    rw [zero_add, add_zero] at hcomb
    refine hcomb.congr fun T => ?_
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have hscaled := (hshifted.const_mul (cexp (-(I * (a : ℂ) * (t : ℂ))))).const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  have htarget : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (cexp (-(I * (a : ℂ) * (t : ℂ))) * (-2 * Real.pi * I * cexp (-((b : ℂ) * (t : ℂ))))) =
      -I * cexp (-(I * (a : ℂ) * (t : ℂ)) - (b : ℂ) * (t : ℂ)) := by
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [sub_eq_add_neg, Complex.exp_add]
    push_cast
    field_simp [hpiC]
  rw [htarget] at hscaled
  refine hscaled.congr fun T => ?_
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_right (a := -T) (b := T) g a
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun om _ => ?_
  dsimp [g]
  rw [← mul_div_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring
