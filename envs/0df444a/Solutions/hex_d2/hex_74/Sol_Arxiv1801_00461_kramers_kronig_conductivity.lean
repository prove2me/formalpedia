-- Prove2me | solution 1 for Arxiv1801_00461.kramers_kronig_conductivity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:00:38.701504+00:00
-- url     : https://prove2.me/submissions/4ddfb15c-d8d9-4367-b007-923b7eb82a82

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic

open MeasureTheory Filter Topology Arxiv1801_00461

/-! ### Part 1: Basic bounds, parity, and lower half-plane properties of `causalFT` -/

private lemma norm_exp_neg_I_mul_of_im_nonpos {ω : ℂ} (hω : ω.im ≤ 0) {τ : ℝ} (hτ : 0 < τ) :
    ‖Complex.exp (-(Complex.I * ω * τ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (-(Complex.I * ω * (τ : ℂ))).re = ω.im * τ := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hω hτ.le)

private lemma integrableOn_causalFT_integrand (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0))
    {ω : ℂ} (hω : ω.im ≤ 0) :
    IntegrableOn (fun τ : ℝ => (f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ))) (Set.Ioi 0) := by
  refine Integrable.mono' hf.norm ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    calc ‖(f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ))‖
        = ‖f τ‖ * ‖Complex.exp (-(Complex.I * ω * τ))‖ := by
          rw [norm_mul, Complex.norm_real]
      _ ≤ ‖f τ‖ * 1 := by
          gcongr
          exact norm_exp_neg_I_mul_of_im_nonpos hω hτ
      _ = ‖f τ‖ := mul_one _

private lemma norm_causalFT_le (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0))
    {ω : ℂ} (hω : ω.im ≤ 0) :
    ‖causalFT f ω‖ ≤ ∫ τ in Set.Ioi (0 : ℝ), ‖f τ‖ := by
  unfold causalFT
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae (integrableOn_causalFT_integrand f hf hω).norm hf.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  calc ‖(f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ))‖
      = ‖f τ‖ * ‖Complex.exp (-(Complex.I * ω * τ))‖ := by
        rw [norm_mul, Complex.norm_real]
    _ ≤ ‖f τ‖ * 1 := by
        gcongr
        exact norm_exp_neg_I_mul_of_im_nonpos hω hτ
    _ = ‖f τ‖ := mul_one _

private lemma continuous_causalFT_real (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0)) :
    Continuous (fun a : ℝ => causalFT f a) := by
  refine continuous_of_dominated
    (bound := fun τ : ℝ => ‖f τ‖)
    (fun a => (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable)
    (fun a => ?_)
    hf.norm
    (Filter.Eventually.of_forall fun τ => by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hω : ((a : ℂ)).im ≤ 0 := by simp
  calc ‖(f τ : ℂ) * Complex.exp (-(Complex.I * (a : ℂ) * τ))‖
      = ‖f τ‖ * ‖Complex.exp (-(Complex.I * (a : ℂ) * τ))‖ := by
        rw [norm_mul, Complex.norm_real]
    _ ≤ ‖f τ‖ * 1 := by
        gcongr
        exact norm_exp_neg_I_mul_of_im_nonpos hω hτ
    _ = ‖f τ‖ := mul_one _

private lemma causalFT_neg_real (f : ℝ → ℝ) (ω : ℝ) :
    causalFT f ((-ω : ℝ) : ℂ) = starRingEnd ℂ (causalFT f ω) := by
  unfold causalFT
  rw [← integral_conj]
  congr 1 with τ
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

/-! ### Part 2: Dirichlet integral uniform bound and value `π / 2` -/

private lemma abs_sin_div_le_one (x : ℝ) : |Real.sin x / x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [abs_div, div_le_one (abs_pos.mpr hx)]
    exact Real.abs_sin_le_abs

private lemma intervalIntegrable_sin_div (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => Real.sin x / x) volume a b := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.sin x / x)
      (volume.restrict (Set.uIoc a b)) :=
    (Real.continuous_sin.measurable.div measurable_id).aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ))) hmeas ?_
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [Real.norm_eq_abs]
    exact abs_sin_div_le_one x

private lemma abs_integral_sin_div_le_four {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ x in a..b, Real.sin x / x| ≤ 4 := by
  have hle_one : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → |∫ x in u..v, Real.sin x / x| ≤ 1 := by
    intro u v hu huv hv1
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
      (f := fun x => Real.sin x / x) (C := 1) (fun x _ => by
        rw [Real.norm_eq_abs]; exact abs_sin_div_le_one x)
    rw [Real.norm_eq_abs] at hnorm
    calc |∫ x in u..v, Real.sin x / x| ≤ 1 * |v - u| := hnorm
      _ = v - u := by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
      _ ≤ 1 := by linarith
  have hge_one : ∀ u v : ℝ, 1 ≤ u → u ≤ v → |∫ x in u..v, Real.sin x / x| ≤ 3 := by
    intro u v hu huv
    have hmem_pos : ∀ x ∈ Set.uIcc u v, 0 < x := by
      intro x hx
      rw [Set.uIcc_of_le huv] at hx
      linarith [hx.1]
    have hne : ∀ x ∈ Set.uIcc u v, x ≠ 0 := fun x hx => (hmem_pos x hx).ne'
    have hu_deriv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t => -Real.cos t) (Real.sin x) x := by
      intro x _
      have h := (Real.hasDerivAt_cos x).const_mul (-1)
      have hval : -1 * -Real.sin x = Real.sin x := by ring
      rw [hval] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
    have hv_deriv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t => t⁻¹) (-(x ^ 2)⁻¹) x :=
      fun x hx => hasDerivAt_inv (hne x hx)
    have hcont_u' : ContinuousOn Real.sin (Set.uIcc u v) := Real.continuous_sin.continuousOn
    have hcont_v' : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Set.uIcc u v) := by
      refine ContinuousOn.neg ?_
      refine ContinuousOn.inv₀ (continuousOn_pow 2) ?_
      intro x hx
      exact pow_ne_zero 2 (hne x hx)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      hu_deriv hv_deriv hcont_u'.intervalIntegrable hcont_v'.intervalIntegrable
    have hsin_eq : (∫ x in u..v, Real.sin x / x) =
        (-Real.cos v * v⁻¹ - -Real.cos u * u⁻¹) - ∫ x in u..v, (-Real.cos x) * -(x ^ 2)⁻¹ := by
      have h1 : (∫ x in u..v, Real.sin x / x) = ∫ x in u..v, Real.sin x * x⁻¹ := by
        simp [div_eq_mul_inv]
      rw [h1]
      linarith [hibp]
    rw [hsin_eq]
    have hrem : |∫ x in u..v, (-Real.cos x) * -(x ^ 2)⁻¹| ≤ 1 := by
      have hbound : ∀ᵐ x ∂volume, x ∈ Set.Ioc u v → ‖(-Real.cos x) * -(x ^ 2)⁻¹‖ ≤ (x ^ 2)⁻¹ := by
        refine Filter.Eventually.of_forall fun x hx => ?_
        have hx0 : 0 < x ^ 2 := sq_pos_of_pos (lt_of_lt_of_le (by linarith) hx.1.le)
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_neg, abs_of_pos (inv_pos.mpr hx0)]
        calc |Real.cos x| * (x ^ 2)⁻¹ ≤ 1 * (x ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one x) (inv_nonneg.mpr hx0.le)
          _ = (x ^ 2)⁻¹ := one_mul _
      have hint_inv : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume u v := by
        refine (ContinuousOn.inv₀ (continuousOn_pow 2)
          (fun x hx => pow_ne_zero 2 (hne x hx))).intervalIntegrable
      have hle := intervalIntegral.norm_integral_le_of_norm_le huv hbound hint_inv
      rw [Real.norm_eq_abs] at hle
      have hftc : (∫ x in u..v, (x ^ 2)⁻¹) = -v⁻¹ - -u⁻¹ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -t⁻¹) (fun x hx => ?_) hint_inv
        have h := (hasDerivAt_inv (hne x hx)).const_mul (-1)
        have hval : -1 * -(x ^ 2)⁻¹ = (x ^ 2)⁻¹ := by ring
        rw [hval] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
      rw [hftc] at hle
      have hu_inv : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
      have hv_inv : 0 ≤ v⁻¹ := inv_nonneg.mpr (by linarith)
      linarith
    have hcos_v : |-Real.cos v * v⁻¹| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by linarith : 0 < v))]
      calc |Real.cos v| * v⁻¹ ≤ 1 * 1 :=
            mul_le_mul (Real.abs_cos_le_one v) (inv_le_one_of_one_le₀ (by linarith))
              (inv_nonneg.mpr (by linarith)) zero_le_one
        _ = 1 := one_mul 1
    have hcos_u : |-Real.cos u * u⁻¹| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by linarith : 0 < u))]
      calc |Real.cos u| * u⁻¹ ≤ 1 * 1 :=
            mul_le_mul (Real.abs_cos_le_one u) (inv_le_one_of_one_le₀ hu)
              (inv_nonneg.mpr (by linarith)) zero_le_one
        _ = 1 := one_mul 1
    have htri1 : |(-Real.cos v * v⁻¹ - -Real.cos u * u⁻¹) - ∫ x in u..v, (-Real.cos x) * -(x ^ 2)⁻¹| ≤
        |-Real.cos v * v⁻¹ - -Real.cos u * u⁻¹| + |∫ x in u..v, (-Real.cos x) * -(x ^ 2)⁻¹| :=
      abs_sub _ _
    have htri2 : |-Real.cos v * v⁻¹ - -Real.cos u * u⁻¹| ≤ |-Real.cos v * v⁻¹| + |-Real.cos u * u⁻¹| :=
      abs_sub _ _
    linarith
  by_cases hb1 : b ≤ 1
  · exact (hle_one a b ha hab hb1).trans (by norm_num)
  · have hb1' : 1 < b := lt_of_not_ge hb1
    by_cases ha1 : 1 ≤ a
    · exact (hge_one a b ha1 hab).trans (by norm_num)
    · have ha1' : a < 1 := lt_of_not_ge ha1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sin_div a 1) (intervalIntegrable_sin_div 1 b)]
      calc |(∫ x in a..1, Real.sin x / x) + ∫ x in 1..b, Real.sin x / x|
          ≤ |∫ x in a..1, Real.sin x / x| + |∫ x in 1..b, Real.sin x / x| := abs_add_le _ _
        _ ≤ 1 + 3 := add_le_add (hle_one a 1 ha ha1'.le le_rfl) (hge_one 1 b le_rfl hb1'.le)
        _ = 4 := by norm_num

private lemma hasDerivAt_neg_inv_exp_neg_mul {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -(1 / x) * Real.exp (-(t * x))) (Real.exp (-(t * x))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(t * x)) (-x) t := by
    have ha := (hasDerivAt_id t).const_mul (-x)
    rw [mul_one] at ha
    exact ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by dsimp only [id]; ring)
  have h2 := h1.exp.const_mul (-(1 / x))
  have hval : -(1 / x) * (Real.exp (-(t * x)) * -x) = Real.exp (-(t * x)) := by
    field_simp [hx.ne']
  rwa [hval] at h2

private lemma integrableOn_Ioi_exp_neg_mul {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(t * x))) (Set.Ioi 0) := by
  have htend : Tendsto (fun t : ℝ => -(1 / x) * Real.exp (-(t * x))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -(t * x)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hx tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (-(1 / x))
  exact integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hasDerivAt_neg_inv_exp_neg_mul hx t)
    (fun t _ => (Real.exp_pos _).le) htend

private lemma integral_Ioi_exp_neg_mul {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t * x)) = 1 / x := by
  have htend : Tendsto (fun t : ℝ => -(1 / x) * Real.exp (-(t * x))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ => -(t * x)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hx tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (-(1 / x))
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun t _ => hasDerivAt_neg_inv_exp_neg_mul hx t)
    (fun t _ => (Real.exp_pos _).le) htend
  simpa using hres

private lemma integral_sin_mul_exp_neg (R t : ℝ) :
    ∫ x in (0 : ℝ)..R, Real.sin x * Real.exp (-(t * x)) =
      1 / (1 + t ^ 2) - Real.exp (-(t * R)) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2) := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  let H : ℝ → ℝ := fun x => -Real.exp (-(t * x)) * (t * Real.sin x + Real.cos x) / (1 + t ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc 0 R, HasDerivAt H (Real.sin x * Real.exp (-(t * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -Real.exp (-(t * x))) (t * Real.exp (-(t * x))) x := by
      have ha : HasDerivAt (fun x : ℝ => -(t * x)) (-t) x := by
        have h := (hasDerivAt_id x).const_mul (-t)
        rw [mul_one] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by dsimp only [id]; ring)
      have hb := ha.exp.const_mul (-1)
      have hval : -1 * (Real.exp (-(t * x)) * -t) = t * Real.exp (-(t * x)) := by ring
      rw [hval] at hb
      exact hb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by ring)
    have h2 : HasDerivAt (fun x : ℝ => t * Real.sin x + Real.cos x)
        (t * Real.cos x - Real.sin x) x := by
      have ha := (Real.hasDerivAt_sin x).const_mul t
      have hb := Real.hasDerivAt_cos x
      have h := ha.add hb
      have hval : t * Real.cos x + -Real.sin x = t * Real.cos x - Real.sin x := by ring
      rwa [hval] at h
    have h3 := (h1.mul h2).div_const (1 + t ^ 2)
    have hval : (t * Real.exp (-(t * x)) * (t * Real.sin x + Real.cos x) +
        -Real.exp (-(t * x)) * (t * Real.cos x - Real.sin x)) / (1 + t ^ 2) =
        Real.sin x * Real.exp (-(t * x)) := by
      field_simp [hden]
      ring
    rwa [hval] at h3
  have hcont : Continuous (fun x : ℝ => Real.sin x * Real.exp (-(t * x))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)
  rw [hftc]
  dsimp only [H]
  simp only [mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, zero_add]
  ring

private lemma integral_Ioi_one_div_one_add_sq :
    ∫ t in Set.Ioi (0 : ℝ), (1 / (1 + t ^ 2) : ℝ) = Real.pi / 2 := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := by
    intro t _
    simpa [one_div] using Real.hasDerivAt_arctan t
  have hnonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 / (1 + t ^ 2) : ℝ) := fun t _ => by positivity
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  simpa [Real.arctan_zero] using hres

private lemma continuous_rem_integrand (R : ℝ) :
    Continuous (fun t : ℝ => Real.exp (-(t * R)) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2)) :=
  Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

private lemma dirichlet_tendsto_atTop :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, Real.sin x / x) atTop (𝓝 (Real.pi / 2)) := by
  have hformula : ∀ R : ℝ, 0 < R →
      (∫ x in (0 : ℝ)..R, Real.sin x / x) =
        Real.pi / 2 - ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(t * R)) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2) := by
    intro R hR
    set μx : Measure ℝ := volume.restrict (Set.Ioc 0 R)
    set μt : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    have hprod_int : Integrable (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp (-(p.2 * p.1)))
        (μx.prod μt) := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => Real.sin p.1 * Real.exp (-(p.2 * p.1))) (μx.prod μt) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ => Real.sin p.1 * Real.exp (-(p.2 * p.1))).aestronglyMeasurable
      rw [integrable_prod_iff hmeas]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact (integrableOn_Ioi_exp_neg_mul hx.1).const_mul (Real.sin x)
      · have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) μx := integrable_const 1
        refine hconst.mono' ?_ ?_
        · exact ((Real.continuous_sin.comp continuous_fst).mul
            (Real.continuous_exp.comp ((continuous_snd.mul continuous_fst).neg))).aestronglyMeasurable.norm.integral_prod_right'
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hnorm_eq : (∫ t in Set.Ioi (0 : ℝ), ‖Real.sin x * Real.exp (-(t * x))‖) =
              |Real.sin x / x| := by
            simp_rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            rw [integral_const_mul, integral_Ioi_exp_neg_mul hx.1, abs_div, abs_of_pos hx.1,
                mul_one_div]
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_eq]
          exact abs_sin_div_le_one x
    have hlhs : (∫ x in (0 : ℝ)..R, Real.sin x / x) =
        ∫ x in Set.Ioc 0 R, ∫ t in Set.Ioi (0 : ℝ), Real.sin x * Real.exp (-(t * x)) := by
      rw [intervalIntegral.integral_of_le hR.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      rw [integral_const_mul, integral_Ioi_exp_neg_mul hx.1, mul_one_div]
    rw [hlhs, integral_integral_swap hprod_int]
    have hrhs_eq : (∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioc 0 R, Real.sin x * Real.exp (-(t * x))) =
        ∫ t in Set.Ioi (0 : ℝ),
          (1 / (1 + t ^ 2) - Real.exp (-(t * R)) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2)) := by
      congr 1 with t
      rw [← intervalIntegral.integral_of_le hR.le, integral_sin_mul_exp_neg R t]
    rw [hrhs_eq]
    have hint1 : IntegrableOn (fun t : ℝ => (1 / (1 + t ^ 2) : ℝ)) (Set.Ioi 0) := by
      have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := by
        intro t _; simpa [one_div] using Real.hasDerivAt_arctan t
      exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => by positivity)
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    have hint2 : IntegrableOn
        (fun t : ℝ => Real.exp (-(t * R)) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2))
        (Set.Ioi 0) := by
      have hexp_int : IntegrableOn (fun t : ℝ => 2 * Real.exp (-(t * R))) (Set.Ioi 0) :=
        (integrableOn_Ioi_exp_neg_mul hR).const_mul 2
      refine hexp_int.mono' (continuous_rem_integrand R).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hden : 0 < 1 + t ^ 2 := by positivity
      have hnum : |t * Real.sin R + Real.cos R| ≤ 2 * (1 + t ^ 2) := by
        calc |t * Real.sin R + Real.cos R|
            ≤ |t * Real.sin R| + |Real.cos R| := abs_add_le _ _
          _ = t * |Real.sin R| + |Real.cos R| := by rw [abs_mul, abs_of_pos ht]
          _ ≤ t * 1 + 1 := by gcongr; exact Real.abs_sin_le_one R; exact Real.abs_cos_le_one R
          _ ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden,
          div_le_iff₀ hden]
      calc Real.exp (-(t * R)) * |t * Real.sin R + Real.cos R|
          ≤ Real.exp (-(t * R)) * (2 * (1 + t ^ 2)) :=
            mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le
        _ = 2 * Real.exp (-(t * R)) * (1 + t ^ 2) := by ring
    rw [integral_sub hint1 hint2, integral_Ioi_one_div_one_add_sq]
  have hrem_zero : Tendsto
      (fun R : ℝ => ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(t * R)) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2))
      atTop (𝓝 0) := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * Real.exp (-t)) (Set.Ioi 0) := by
      have h := (integrableOn_Ioi_exp_neg_mul zero_lt_one).const_mul 2
      refine h.congr (Filter.Eventually.of_forall fun t => ?_)
      simp
    have hres := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (l := atTop)
      (bound := fun t : ℝ => 2 * Real.exp (-t))
      (F := fun R t => Real.exp (-(t * R)) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2))
      (f := fun _ => (0 : ℝ))
      (Filter.Eventually.of_forall fun R => (continuous_rem_integrand R).aestronglyMeasurable)
      ?_
      hdom
      ?_
    · simpa using hres
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hden : 0 < 1 + t ^ 2 := by positivity
      have hnum : |t * Real.sin R + Real.cos R| ≤ 2 * (1 + t ^ 2) := by
        calc |t * Real.sin R + Real.cos R|
            ≤ |t * Real.sin R| + |Real.cos R| := abs_add_le _ _
          _ = t * |Real.sin R| + |Real.cos R| := by rw [abs_mul, abs_of_pos ht]
          _ ≤ t * 1 + 1 := by gcongr; exact Real.abs_sin_le_one R; exact Real.abs_cos_le_one R
          _ ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
      have hexp : Real.exp (-(t * R)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden,
          div_le_iff₀ hden]
      calc Real.exp (-(t * R)) * |t * Real.sin R + Real.cos R|
          ≤ Real.exp (-t) * (2 * (1 + t ^ 2)) :=
            mul_le_mul hexp hnum (abs_nonneg _) (Real.exp_pos _).le
        _ = 2 * Real.exp (-t) * (1 + t ^ 2) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hexp_zero : Tendsto (fun R : ℝ => 2 * Real.exp (-(t * R))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun R : ℝ => -(t * R)) atTop atBot :=
          Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop ht tendsto_id)
        simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
      refine squeeze_zero_norm' ?_ hexp_zero
      refine Filter.Eventually.of_forall fun R => ?_
      have hden : 0 < 1 + t ^ 2 := by positivity
      have hnum : |t * Real.sin R + Real.cos R| ≤ 2 * (1 + t ^ 2) := by
        calc |t * Real.sin R + Real.cos R|
            ≤ |t * Real.sin R| + |Real.cos R| := abs_add_le _ _
          _ = t * |Real.sin R| + |Real.cos R| := by rw [abs_mul, abs_of_pos ht]
          _ ≤ t * 1 + 1 := by gcongr; exact Real.abs_sin_le_one R; exact Real.abs_cos_le_one R
          _ ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden,
          div_le_iff₀ hden]
      calc Real.exp (-(t * R)) * |t * Real.sin R + Real.cos R|
          ≤ Real.exp (-(t * R)) * (2 * (1 + t ^ 2)) :=
            mul_le_mul_of_nonneg_left hnum (Real.exp_pos _).le
        _ = 2 * Real.exp (-(t * R)) * (1 + t ^ 2) := by ring
  have hsub : Tendsto (fun R : ℝ => Real.pi / 2 - ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(t * R)) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2))
      atTop (𝓝 (Real.pi / 2 - 0)) := tendsto_const_nhds.sub hrem_zero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  exact (hformula R hR).symm

private lemma dirichlet_tendsto_nhdsGT {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun δ : ℝ => ∫ x in (δ * τ)..(τ / δ), Real.sin x / x)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  have hhi : Tendsto (fun δ : ℝ => ∫ x in (0 : ℝ)..(τ / δ), Real.sin x / x)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
    have hdiv : Tendsto (fun δ : ℝ => τ / δ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.const_mul_atTop hτ tendsto_inv_nhdsGT_zero
    exact dirichlet_tendsto_atTop.comp hdiv
  have hlo : Tendsto (fun δ : ℝ => ∫ x in (0 : ℝ)..(δ * τ), Real.sin x / x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hzero : Tendsto (fun δ : ℝ => δ * τ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hid.mul_const τ
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ * τ)
      (f := fun x => Real.sin x / x) (C := 1) (fun x _ => by
        rw [Real.norm_eq_abs]; exact abs_sin_div_le_one x)
    simpa [abs_of_pos (mul_pos hδ hτ)] using hle
  have hdiff := hhi.sub hlo
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_div 0 (δ * τ)) (intervalIntegrable_sin_div (δ * τ) (τ / δ))
  linarith

/-! ### Part 3: Symmetrized Hilbert integral via Fubini and DCT -/

private def symRegion (ω δ : ℝ) : Set ℝ :=
  {a : ℝ | δ < |a - ω| ∧ |a - ω| < 1 / δ}

private lemma measurableSet_symRegion (ω δ : ℝ) : MeasurableSet (symRegion ω δ) := by
  unfold symRegion
  exact (measurableSet_lt measurable_const (measurable_id.sub_const ω).abs).inter
    (measurableSet_lt (measurable_id.sub_const ω).abs measurable_const)

private lemma measurableSet_pvRegion (ω δ : ℝ) : MeasurableSet (pvRegion ω δ) := by
  unfold pvRegion
  exact (measurableSet_lt measurable_const (measurable_id.sub_const ω).abs).inter
    ((measurableSet_lt measurable_const measurable_id.abs).inter
      (measurableSet_lt measurable_id.abs measurable_const))

private lemma inner_sym_exp_integral (ω τ δ : ℝ) (hτ : 0 < τ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫ a in symRegion ω δ, Complex.exp (-(Complex.I * a * τ)) / ((a - ω : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ω * τ)) *
        (-2 * Complex.I * ((∫ x in (δ * τ)..(τ / δ), Real.sin x / x : ℝ) : ℂ)) := by
  have hδ_lt_inv : δ < 1 / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith
  let T : Set ℝ := {s : ℝ | δ < |s| ∧ |s| < 1 / δ}
  have hT_eq : T = Set.Ioo (-(1 / δ)) (-δ) ∪ Set.Ioo δ (1 / δ) := by
    ext s
    simp only [T, Set.mem_union, Set.mem_Ioo]
    constructor
    · intro ⟨h1, h2⟩
      rcases le_or_gt 0 s with hs | hs
      · right
        rw [abs_of_nonneg hs] at h1 h2
        exact ⟨h1, h2⟩
      · left
        rw [abs_of_neg hs] at h1 h2
        exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hs : s < 0 := by linarith
        show δ < |s| ∧ |s| < 1 / δ
        rw [abs_of_neg hs]
        exact ⟨by linarith, by linarith⟩
      · have hs : 0 ≤ s := by linarith
        show δ < |s| ∧ |s| < 1 / δ
        rw [abs_of_nonneg hs]
        exact ⟨h1, h2⟩
  have hshift : (∫ a in symRegion ω δ, Complex.exp (-(Complex.I * a * τ)) / ((a - ω : ℝ) : ℂ)) =
      ∫ s in T, Complex.exp (-(Complex.I * ((s + ω : ℝ) : ℂ) * τ)) / (s : ℂ) := by
    rw [← integral_indicator (measurableSet_symRegion ω δ),
        ← integral_indicator (by rw [hT_eq]; exact measurableSet_Ioo.union measurableSet_Ioo)]
    rw [← integral_add_right_eq_self _ ω]
    congr 1 with s
    have hmem : s + ω ∈ symRegion ω δ ↔ s ∈ T := by
      simp [symRegion, T]
    by_cases hs : s ∈ T
    · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs]
      simp
    · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
  rw [hshift]
  have hfactor : (∫ s in T, Complex.exp (-(Complex.I * ((s + ω : ℝ) : ℂ) * τ)) / (s : ℂ)) =
      Complex.exp (-(Complex.I * ω * τ)) *
        ∫ s in T, Complex.exp (-(Complex.I * s * τ)) / (s : ℂ) := by
    rw [← integral_const_mul]
    congr 1 with s
    have hexp : Complex.exp (-(Complex.I * ((s + ω : ℝ) : ℂ) * (τ : ℂ))) =
        Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ))) *
        Complex.exp (-(Complex.I * (s : ℂ) * (τ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, mul_div_assoc]
  rw [hfactor]
  congr 1
  rw [hT_eq]
  have hdisj : Disjoint (Set.Ioo (-(1 / δ)) (-δ)) (Set.Ioo δ (1 / δ)) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    linarith [hs1.2, hs2.1]
  have hint_pos : IntegrableOn (fun s : ℝ => Complex.exp (-(Complex.I * s * τ)) / (s : ℂ))
      (Set.Ioo δ (1 / δ)) := by
    have hcont : ContinuousOn (fun s : ℝ => Complex.exp (-(Complex.I * s * τ)) / (s : ℂ))
        (Set.Icc δ (1 / δ)) := by
      refine ContinuousOn.div (by fun_prop) Complex.continuous_ofReal.continuousOn ?_
      intro s hs
      exact Complex.ofReal_ne_zero.mpr (by linarith [hs.1])
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_neg : IntegrableOn (fun s : ℝ => Complex.exp (-(Complex.I * s * τ)) / (s : ℂ))
      (Set.Ioo (-(1 / δ)) (-δ)) := by
    have hcont : ContinuousOn (fun s : ℝ => Complex.exp (-(Complex.I * s * τ)) / (s : ℂ))
        (Set.Icc (-(1 / δ)) (-δ)) := by
      refine ContinuousOn.div (by fun_prop) Complex.continuous_ofReal.continuousOn ?_
      intro s hs
      exact Complex.ofReal_ne_zero.mpr (by linarith [hs.2])
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [setIntegral_union hdisj measurableSet_Ioo hint_neg hint_pos]
  have hneg_sub : (∫ s in Set.Ioo (-(1 / δ)) (-δ), Complex.exp (-(Complex.I * s * τ)) / (s : ℂ)) =
      ∫ s in Set.Ioo δ (1 / δ), Complex.exp (Complex.I * s * τ) / (-(s : ℂ)) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
        ← integral_neg_eq_self]
    congr 1 with s
    have hmem : -s ∈ Set.Ioo (-(1 / δ)) (-δ) ↔ s ∈ Set.Ioo δ (1 / δ) := by
      simp only [Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hs : s ∈ Set.Ioo δ (1 / δ)
    · rw [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs]
      push_cast
      ring_nf
    · rw [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
  rw [hneg_sub]
  have hint_neg' : IntegrableOn (fun s : ℝ => Complex.exp (Complex.I * s * τ) / (-(s : ℂ)))
      (Set.Ioo δ (1 / δ)) := by
    have hcont : ContinuousOn (fun s : ℝ => Complex.exp (Complex.I * s * τ) / (-(s : ℂ)))
        (Set.Icc δ (1 / δ)) := by
      refine ContinuousOn.div (by fun_prop) (Complex.continuous_ofReal.neg.continuousOn) ?_
      intro s hs
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by linarith [hs.1]))
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [← integral_add hint_neg' hint_pos]
  have hcomb : (∫ s in Set.Ioo δ (1 / δ),
        (Complex.exp (Complex.I * s * τ) / (-(s : ℂ)) +
          Complex.exp (-(Complex.I * s * τ)) / (s : ℂ))) =
      (-2 * Complex.I) * ∫ s in Set.Ioo δ (1 / δ), ((Real.sin (s * τ) / s : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    congr 1 with s
    have hsin : Complex.exp (-(Complex.I * (s : ℂ) * (τ : ℂ))) -
        Complex.exp (Complex.I * (s : ℂ) * (τ : ℂ)) =
        -2 * Complex.I * ((Real.sin (s * τ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have harg1 : -((s * τ : ℝ) : ℂ) * Complex.I = -(Complex.I * (s : ℂ) * (τ : ℂ)) := by
        push_cast; ring
      have harg2 : ((s * τ : ℝ) : ℂ) * Complex.I = Complex.I * (s : ℂ) * (τ : ℂ) := by
        push_cast; ring
      rw [harg1, harg2]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    rw [div_neg, neg_add_eq_sub, ← sub_div, hsin, Complex.ofReal_div]
    ring
  rw [hcomb]
  have hint_sin : IntegrableOn (fun s : ℝ => Real.sin (s * τ) / s) (Set.Ioo δ (1 / δ)) := by
    have hcont : ContinuousOn (fun s : ℝ => Real.sin (s * τ) / s) (Set.Icc δ (1 / δ)) := by
      refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
      intro s hs
      linarith [hs.1]
    exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hof : (∫ s in Set.Ioo δ (1 / δ), ((Real.sin (s * τ) / s : ℝ) : ℂ)) =
      ((∫ s in Set.Ioo δ (1 / δ), Real.sin (s * τ) / s : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_sin
  rw [hof]
  congr 1
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_lt_inv.le]
  have hscale := intervalIntegral.integral_comp_mul_right
    (f := fun x : ℝ => Real.sin x / x) (a := δ) (b := 1 / δ) (c := τ) hτ.ne'
  have hmul_eq : (∫ s in δ..(1 / δ), Real.sin (s * τ) / s) =
      τ • ∫ s in δ..(1 / δ), Real.sin (s * τ) / (s * τ) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    congr 1 with s
    field_simp [hτ.ne']
  rw [hmul_eq, hscale]
  have hdiv : (1 / δ) * τ = τ / δ := by ring
  rw [hdiv, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hτ.ne', one_mul]

private lemma tendsto_symRegion_hilbert (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0)) (ω : ℝ) :
    Tendsto (fun δ : ℝ => (1 / Real.pi : ℂ) *
        ∫ a in symRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I * causalFT f ω)) := by
  have hrew : (fun δ : ℝ => (1 / Real.pi : ℂ) *
        ∫ a in symRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun δ : ℝ => ∫ τ in Set.Ioi (0 : ℝ),
        (f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)) *
          ((-(2 / Real.pi) * Complex.I) *
            ((∫ x in (δ * τ)..(τ / δ), Real.sin x / x : ℝ) : ℂ))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    set μa : Measure ℝ := volume.restrict (symRegion ω δ)
    set μτ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    have hμa_fin : IsFiniteMeasure μa := by
      refine ⟨?_⟩
      have hsub : symRegion ω δ ⊆ Set.Ioo (ω - 1 / δ) (ω + 1 / δ) := by
        intro a ha
        have hlt : |a - ω| < 1 / δ := ha.2
        rw [abs_lt] at hlt
        exact ⟨by linarith, by linarith⟩
      calc μa Set.univ = volume (symRegion ω δ) := by simp [μa]
        _ ≤ volume (Set.Ioo (ω - 1 / δ) (ω + 1 / δ)) := measure_mono hsub
        _ < ⊤ := measure_Ioo_lt_top
    have hprod_int : Integrable
        (fun p : ℝ × ℝ => (f p.2 : ℂ) * Complex.exp (-(Complex.I * p.1 * p.2)) / ((p.1 - ω : ℝ) : ℂ))
        (μa.prod μτ) := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => (f p.2 : ℂ) * Complex.exp (-(Complex.I * p.1 * p.2)) / ((p.1 - ω : ℝ) : ℂ))
          (μa.prod μτ) := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (f p.2 : ℂ)) (μa.prod μτ) :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_snd
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * p.1 * p.2)))
            (μa.prod μτ) :=
          (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp (-(Complex.I * p.1 * p.2))).aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => (((p.1 - ω : ℝ) : ℂ))⁻¹) (μa.prod μτ) :=
          (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).measurable.inv.aestronglyMeasurable
        have hmul := (h1.mul h2).mul h3
        exact hmul.congr (Filter.Eventually.of_forall fun p => by simp [div_eq_mul_inv])
      have hbound_prod : Integrable (fun p : ℝ × ℝ => (1 / δ) * ‖f p.2‖) (μa.prod μτ) := by
        have h1 : Integrable (fun _ : ℝ => (1 / δ : ℝ)) μa := integrable_const (1 / δ)
        exact h1.mul_prod hf.norm
      refine hbound_prod.mono' hmeas ?_
      have hmem : ∀ᵐ p ∂(μa.prod μτ), p ∈ symRegion ω δ ×ˢ Set.Ioi (0 : ℝ) := by
        rw [show μa.prod μτ = (volume.prod volume).restrict (symRegion ω δ ×ˢ Set.Ioi (0 : ℝ)) from
          Measure.prod_restrict (symRegion ω δ) (Set.Ioi (0 : ℝ))]
        exact ae_restrict_mem ((measurableSet_symRegion ω δ).prod measurableSet_Ioi)
      filter_upwards [hmem] with p hp
      have hre : (-(Complex.I * (p.1 : ℂ) * (p.2 : ℂ))).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_exp, hre, Real.exp_zero, mul_one,
          Complex.norm_real, Real.norm_eq_abs, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hδ.1 hp.1.1.le
    have hpull : (∫ a in symRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ)) =
        ∫ a in symRegion ω δ, ∫ τ in Set.Ioi (0 : ℝ),
          (f τ : ℂ) * Complex.exp (-(Complex.I * a * τ)) / ((a - ω : ℝ) : ℂ) := by
      congr 1 with a
      unfold causalFT
      rw [← integral_div]
    rw [hpull, integral_integral_swap hprod_int, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
    have hinner : (∫ a in symRegion ω δ,
          (f τ : ℂ) * Complex.exp (-(Complex.I * a * τ)) / ((a - ω : ℝ) : ℂ)) =
        (f τ : ℂ) * ∫ a in symRegion ω δ, Complex.exp (-(Complex.I * a * τ)) / ((a - ω : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      congr 1 with a
      ring
    rw [hinner, inner_sym_exp_integral ω τ δ hτ hδ.1 hδ.2]
    ring
  refine Filter.Tendsto.congr' hrew.symm ?_
  have htarget : -Complex.I * causalFT f ω =
      ∫ τ in Set.Ioi (0 : ℝ), (f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)) * (-Complex.I) := by
    unfold causalFT
    rw [← integral_const_mul]
    congr 1 with τ
    ring
  rw [htarget]
  have hdom : Integrable (fun τ : ℝ => (8 / Real.pi) * ‖f τ‖) (volume.restrict (Set.Ioi 0)) :=
    hf.norm.const_mul (8 / Real.pi)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ : ℝ => (8 / Real.pi) * ‖f τ‖) ?_ ?_ hdom ?_
  · refine Filter.Eventually.of_forall fun δ => ?_
    have h1 : AEStronglyMeasurable
        (fun τ : ℝ => (f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
    have h2 : Measurable (fun τ : ℝ => ∫ x in (δ * τ)..(τ / δ), Real.sin x / x) := by
      have hcont_zero : Continuous (fun R : ℝ => ∫ x in (0 : ℝ)..R, Real.sin x / x) :=
        intervalIntegral.continuous_primitive intervalIntegrable_sin_div 0
      have hfun_eq : (fun τ : ℝ => ∫ x in (δ * τ)..(τ / δ), Real.sin x / x) =
          fun τ : ℝ => (∫ x in (0 : ℝ)..(τ / δ), Real.sin x / x) -
            (∫ x in (0 : ℝ)..(δ * τ), Real.sin x / x) := by
        ext τ
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_sin_div 0 (δ * τ)) (intervalIntegrable_sin_div (δ * τ) (τ / δ))]
      rw [hfun_eq]
      exact ((hcont_zero.comp (continuous_id.div_const δ)).sub
        (hcont_zero.comp (continuous_const.mul continuous_id))).measurable
    have h3 : AEStronglyMeasurable
        (fun τ : ℝ => (-(2 / Real.pi) * Complex.I) *
          ((∫ x in (δ * τ)..(τ / δ), Real.sin x / x : ℝ) : ℂ))
        (volume.restrict (Set.Ioi 0)) :=
      (Complex.continuous_ofReal.measurable.comp h2).aestronglyMeasurable.const_mul _
    exact h1.mul h3
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hre : (-(Complex.I * (ω : ℂ) * (τ : ℂ))).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    have hle : δ * τ ≤ τ / δ := by
      have h1 : δ ≤ 1 / δ := by
        rw [le_div_iff₀ hδ.1]
        nlinarith [hδ.1, hδ.2]
      calc δ * τ ≤ (1 / δ) * τ := mul_le_mul_of_nonneg_right h1 hτ.le
        _ = τ / δ := by ring
    have hdir : |∫ x in (δ * τ)..(τ / δ), Real.sin x / x| ≤ 4 :=
      abs_integral_sin_div_le_four (mul_pos hδ.1 hτ) hle
    have hpi : 0 < Real.pi := Real.pi_pos
    have h2pi : ‖(2 : ℂ) / (Real.pi : ℂ)‖ = 2 / Real.pi := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, hre, Real.exp_zero, mul_one,
        norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, h2pi, Complex.norm_real,
        Real.norm_eq_abs]
    calc ‖f τ‖ * (2 / Real.pi * |∫ x in (δ * τ)..(τ / δ), Real.sin x / x|)
        ≤ ‖f τ‖ * (2 / Real.pi * 4) := by gcongr
      _ = 8 / Real.pi * ‖f τ‖ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hdir : Tendsto (fun δ : ℝ => ((∫ x in (δ * τ)..(τ / δ), Real.sin x / x : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi / 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (Real.pi / 2)).comp (dirichlet_tendsto_nhdsGT hτ)
    have hmul := (hdir.const_mul (-(2 / (Real.pi : ℂ)) * Complex.I)).const_mul
      ((f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)))
    have hval : (f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)) *
        (-(2 / (Real.pi : ℂ)) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
        (f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)) * -Complex.I := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    rwa [hval] at hmul

/-! ### Part 4: Comparing `pvRegion ω δ` and `symRegion ω δ` -/

private lemma tendsto_pvRegion_sub_symRegion (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0)) (ω : ℝ) :
    Tendsto (fun δ : ℝ =>
        (∫ a in pvRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ)) -
        (∫ a in symRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set M : ℝ := ∫ τ in Set.Ioi (0 : ℝ), ‖f τ‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hF_bound : ∀ a : ℝ, ‖causalFT f a‖ ≤ M := fun a =>
    norm_causalFT_le f hf (by simp : ((a : ℂ)).im ≤ 0)
  have hF_cont : Continuous (fun a : ℝ => causalFT f a) := continuous_causalFT_real f hf
  by_cases hω0 : ω = 0
  · subst hω0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ _
    have heq : pvRegion 0 δ = symRegion 0 δ := by
      ext a
      simp [pvRegion, symRegion]
    rw [heq, sub_self]
  · have hω_pos : 0 < |ω| := abs_pos.mpr hω0
    set C : ℝ := 4 * M / |ω| + 6 * M * |ω|
    have hzero : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hid.const_mul C
    refine squeeze_zero_norm' ?_ hzero
    have hδ_bound : 0 < min (|ω| / 2) (1 / (2 * (|ω| + 1))) :=
      lt_min (half_pos hω_pos) (one_div_pos.mpr (by linarith))
    filter_upwards [Ioo_mem_nhdsGT hδ_bound] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδ_lt_half : δ < |ω| / 2 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_small : δ < 1 / (2 * (|ω| + 1)) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hinv_big : 2 * |ω| < 1 / δ := by
      have h1 : 2 * (|ω| + 1) < 1 / δ := by
        rw [lt_div_iff₀ hδ0]
        have h2 := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (|ω| + 1))).mp hδ_small
        linarith
      linarith
    let g : ℝ → ℂ := fun a => causalFT f a / ((a - ω : ℝ) : ℂ)
    have hg_int_on : ∀ s : Set ℝ, MeasurableSet s → volume s < ⊤ →
        (∀ a ∈ s, δ < |a - ω|) → IntegrableOn g s := by
      intro s hs hfin hlb
      have hmeas : AEStronglyMeasurable g (volume.restrict s) := by
        have h1 : AEStronglyMeasurable (fun a : ℝ => causalFT f a) (volume.restrict s) :=
          hF_cont.aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun a : ℝ => (((a - ω : ℝ) : ℂ))⁻¹) (volume.restrict s) :=
          (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
        exact (h1.mul h2).congr (Filter.Eventually.of_forall fun a => by simp [g, div_eq_mul_inv])
      have hdom : IntegrableOn (fun _ : ℝ => M / δ) s :=
        integrableOn_const hfin.ne
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_restrict_mem hs] with a ha
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact div_le_div₀ hM (hF_bound a) hδ0 (hlb a ha).le
    have hpv_fin : volume (pvRegion ω δ) < ⊤ := by
      have hsub : pvRegion ω δ ⊆ Set.Ioo (-(1 / δ)) (1 / δ) := fun a ha => abs_lt.mp ha.2.2
      exact (measure_mono hsub).trans_lt measure_Ioo_lt_top
    have hsym_fin : volume (symRegion ω δ) < ⊤ := by
      have hsub : symRegion ω δ ⊆ Set.Ioo (ω - 1 / δ) (ω + 1 / δ) := fun a ha => by
        have hlt := abs_lt.mp ha.2
        exact ⟨by linarith, by linarith⟩
      exact (measure_mono hsub).trans_lt measure_Ioo_lt_top
    have hdiff_eq : (∫ a in pvRegion ω δ, g a) - (∫ a in symRegion ω δ, g a) =
        (∫ a in pvRegion ω δ \ symRegion ω δ, g a) -
        (∫ a in symRegion ω δ \ pvRegion ω δ, g a) := by
      have h1 : pvRegion ω δ = (pvRegion ω δ ∩ symRegion ω δ) ∪ (pvRegion ω δ \ symRegion ω δ) :=
        (Set.inter_union_sdiff _ _).symm
      have h2 : symRegion ω δ = (pvRegion ω δ ∩ symRegion ω δ) ∪ (symRegion ω δ \ pvRegion ω δ) := by
        rw [Set.inter_comm]; exact (Set.inter_union_sdiff _ _).symm
      have hdisj1 : Disjoint (pvRegion ω δ ∩ symRegion ω δ) (pvRegion ω δ \ symRegion ω δ) :=
        Set.disjoint_left.mpr fun a ha1 ha2 => ha2.2 ha1.2
      have hdisj2 : Disjoint (pvRegion ω δ ∩ symRegion ω δ) (symRegion ω δ \ pvRegion ω δ) :=
        Set.disjoint_left.mpr fun a ha1 ha2 => ha2.2 ha1.1
      have hi1 : IntegrableOn g (pvRegion ω δ ∩ symRegion ω δ) :=
        hg_int_on _ ((measurableSet_pvRegion ω δ).inter (measurableSet_symRegion ω δ))
          ((measure_mono Set.inter_subset_left).trans_lt hpv_fin) (fun a ha => ha.1.1)
      have hi2 : IntegrableOn g (pvRegion ω δ \ symRegion ω δ) :=
        hg_int_on _ ((measurableSet_pvRegion ω δ).diff (measurableSet_symRegion ω δ))
          ((measure_mono Set.sdiff_subset).trans_lt hpv_fin) (fun a ha => ha.1.1)
      have hi3 : IntegrableOn g (symRegion ω δ \ pvRegion ω δ) :=
        hg_int_on _ ((measurableSet_symRegion ω δ).diff (measurableSet_pvRegion ω δ))
          ((measure_mono Set.sdiff_subset).trans_lt hsym_fin) (fun a ha => ha.1.1)
      have ha_eq : (∫ a in pvRegion ω δ, g a) =
          (∫ a in pvRegion ω δ ∩ symRegion ω δ, g a) +
          ∫ a in pvRegion ω δ \ symRegion ω δ, g a := by
        conv_lhs => rw [h1]
        exact setIntegral_union hdisj1
          ((measurableSet_pvRegion ω δ).diff (measurableSet_symRegion ω δ)) hi1 hi2
      have hb_eq : (∫ a in symRegion ω δ, g a) =
          (∫ a in pvRegion ω δ ∩ symRegion ω δ, g a) +
          ∫ a in symRegion ω δ \ pvRegion ω δ, g a := by
        conv_lhs => rw [h2]
        exact setIntegral_union hdisj2
          ((measurableSet_symRegion ω δ).diff (measurableSet_pvRegion ω δ)) hi1 hi3
      rw [ha_eq, hb_eq]
      ring
    rw [hdiff_eq]
    have hterm1 : ‖∫ a in pvRegion ω δ \ symRegion ω δ, g a‖ ≤ 2 * M * |ω| * δ := by
      let B1 : Set ℝ := Set.Icc (ω + 1 / δ) (ω + 1 / δ + |ω|) ∪
        Set.Icc (ω - 1 / δ - |ω|) (ω - 1 / δ)
      have hsub1 : pvRegion ω δ \ symRegion ω δ ⊆ B1 := by
        intro a ⟨hpv, hnsym⟩
        have hge : 1 / δ ≤ |a - ω| := le_of_not_gt fun hlt => hnsym ⟨hpv.1, hlt⟩
        have hle : |a - ω| ≤ 1 / δ + |ω| := by
          calc |a - ω| ≤ |a| + |ω| := abs_sub a ω
            _ ≤ 1 / δ + |ω| := by linarith [hpv.2.2]
        rcases le_or_gt ω a with h | h
        · left
          rw [abs_of_nonneg (sub_nonneg.mpr h)] at hge hle
          exact ⟨by linarith, by linarith⟩
        · right
          rw [abs_of_neg (sub_neg.mpr h)] at hge hle
          exact ⟨by linarith, by linarith⟩
      have hmeas1 : (volume (pvRegion ω δ \ symRegion ω δ)).toReal ≤ 2 * |ω| := by
        have hvolB : volume B1 ≤ ENNReal.ofReal (2 * |ω|) := by
          calc volume B1
              ≤ volume (Set.Icc (ω + 1 / δ) (ω + 1 / δ + |ω|)) +
                volume (Set.Icc (ω - 1 / δ - |ω|) (ω - 1 / δ)) := measure_union_le _ _
            _ = ENNReal.ofReal |ω| + ENNReal.ofReal |ω| := by
                rw [Real.volume_Icc, Real.volume_Icc]
                ring_nf
            _ = ENNReal.ofReal (2 * |ω|) := by
                rw [← ENNReal.ofReal_add hω_pos.le hω_pos.le, two_mul]
        have hle := (measure_mono hsub1).trans hvolB
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
      have hpt1 : ∀ a ∈ pvRegion ω δ \ symRegion ω δ, ‖g a‖ ≤ M * δ := by
        intro a ⟨hpv, hnsym⟩
        have hge : 1 / δ ≤ |a - ω| := le_of_not_gt fun hlt => hnsym ⟨hpv.1, hlt⟩
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        calc ‖causalFT f a‖ / |a - ω| ≤ M / (1 / δ) :=
              div_le_div₀ hM (hF_bound a) (one_div_pos.mpr hδ0) hge
          _ = M * δ := by field_simp [hδ0.ne']
      calc ‖∫ a in pvRegion ω δ \ symRegion ω δ, g a‖
          ≤ (M * δ) * (volume (pvRegion ω δ \ symRegion ω δ)).toReal :=
            norm_setIntegral_le_of_norm_le_const
              ((measure_mono Set.sdiff_subset).trans_lt hpv_fin) hpt1
        _ ≤ (M * δ) * (2 * |ω|) := mul_le_mul_of_nonneg_left hmeas1 (by positivity)
        _ = 2 * M * |ω| * δ := by ring
    have hterm2 : ‖∫ a in symRegion ω δ \ pvRegion ω δ, g a‖ ≤
        (4 * M / |ω| + 4 * M * |ω|) * δ := by
      let S1 : Set ℝ := {a ∈ symRegion ω δ \ pvRegion ω δ | |a| ≤ δ}
      let S2 : Set ℝ := {a ∈ symRegion ω δ \ pvRegion ω δ | δ < |a|}
      have hS1_m : MeasurableSet S1 :=
        ((measurableSet_symRegion ω δ).diff (measurableSet_pvRegion ω δ)).inter
          (measurableSet_le measurable_id.abs measurable_const)
      have hS2_m : MeasurableSet S2 :=
        ((measurableSet_symRegion ω δ).diff (measurableSet_pvRegion ω δ)).inter
          (measurableSet_lt measurable_const measurable_id.abs)
      have hunion : symRegion ω δ \ pvRegion ω δ = S1 ∪ S2 := by
        ext a
        simp only [S1, S2, Set.mem_union]
        constructor
        · intro ha
          rcases le_or_gt |a| δ with h | h
          · exact Or.inl ⟨ha, h⟩
          · exact Or.inr ⟨ha, h⟩
        · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      have hdisj : Disjoint S1 S2 := by
        rw [Set.disjoint_left]
        intro a ha1 ha2
        linarith [ha1.2, ha2.2]
      have hiS1 : IntegrableOn g S1 :=
        hg_int_on S1 hS1_m
          ((measure_mono (fun a ha => ha.1.1)).trans_lt hsym_fin) (fun a ha => ha.1.1.1)
      have hiS2 : IntegrableOn g S2 :=
        hg_int_on S2 hS2_m
          ((measure_mono (fun a ha => ha.1.1)).trans_lt hsym_fin) (fun a ha => ha.1.1.1)
      rw [hunion, setIntegral_union hdisj hS2_m hiS1 hiS2]
      have hboundS1 : ‖∫ a in S1, g a‖ ≤ 4 * M / |ω| * δ := by
        have hsub : S1 ⊆ Set.Icc (-δ) δ := fun a ha => abs_le.mp ha.2
        have hvol : (volume S1).toReal ≤ 2 * δ := by
          have hv : volume S1 ≤ ENNReal.ofReal (2 * δ) := by
            calc volume S1 ≤ volume (Set.Icc (-δ) δ) := measure_mono hsub
              _ = ENNReal.ofReal (2 * δ) := by rw [Real.volume_Icc]; ring_nf
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hv
        have hpt : ∀ a ∈ S1, ‖g a‖ ≤ 2 * M / |ω| := by
          intro a ha
          have hlb : |ω| / 2 ≤ |a - ω| := by
            have htri : |ω| ≤ |a - ω| + |a| := by
              have := abs_add_le (ω - a) a
              rw [sub_add_cancel, abs_sub_comm] at this
              exact this
            linarith [ha.2]
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
          calc ‖causalFT f a‖ / |a - ω| ≤ M / (|ω| / 2) :=
                div_le_div₀ hM (hF_bound a) (half_pos hω_pos) hlb
            _ = 2 * M / |ω| := by ring
        calc ‖∫ a in S1, g a‖
            ≤ (2 * M / |ω|) * (volume S1).toReal :=
              norm_setIntegral_le_of_norm_le_const
                ((measure_mono (fun a ha => ha.1.1)).trans_lt hsym_fin) hpt
          _ ≤ (2 * M / |ω|) * (2 * δ) := mul_le_mul_of_nonneg_left hvol (by positivity)
          _ = 4 * M / |ω| * δ := by ring
      have hboundS2 : ‖∫ a in S2, g a‖ ≤ 4 * M * |ω| * δ := by
        let B2 : Set ℝ := Set.Icc (1 / δ) (1 / δ + |ω|) ∪ Set.Icc (-(1 / δ) - |ω|) (-(1 / δ))
        have hsub : S2 ⊆ B2 := by
          intro a ⟨⟨hsym, hnpv⟩, hgt⟩
          have hge : 1 / δ ≤ |a| := le_of_not_gt fun hlt => hnpv ⟨hsym.1, hgt, hlt⟩
          have hle : |a| ≤ 1 / δ + |ω| := by
            have htri : |a| ≤ |a - ω| + |ω| := by
              have := abs_add_le (a - ω) ω
              simpa using this
            linarith [hsym.2]
          rcases le_or_gt 0 a with h | h
          · left; rw [abs_of_nonneg h] at hge hle; exact ⟨hge, hle⟩
          · right; rw [abs_of_neg h] at hge hle; exact ⟨by linarith, by linarith⟩
        have hvol : (volume S2).toReal ≤ 2 * |ω| := by
          have hv : volume B2 ≤ ENNReal.ofReal (2 * |ω|) := by
            calc volume B2
                ≤ volume (Set.Icc (1 / δ) (1 / δ + |ω|)) +
                  volume (Set.Icc (-(1 / δ) - |ω|) (-(1 / δ))) := measure_union_le _ _
              _ = ENNReal.ofReal |ω| + ENNReal.ofReal |ω| := by
                  rw [Real.volume_Icc, Real.volume_Icc]; ring_nf
              _ = ENNReal.ofReal (2 * |ω|) := by
                  rw [← ENNReal.ofReal_add hω_pos.le hω_pos.le, two_mul]
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hv)
        have hpt : ∀ a ∈ S2, ‖g a‖ ≤ 2 * M * δ := by
          intro a ⟨⟨hsym, hnpv⟩, hgt⟩
          have hge : 1 / δ ≤ |a| := le_of_not_gt fun hlt => hnpv ⟨hsym.1, hgt, hlt⟩
          have hlb : 1 / (2 * δ) ≤ |a - ω| := by
            have htri : |a| ≤ |a - ω| + |ω| := by
              have := abs_add_le (a - ω) ω
              simpa using this
            have h12 : 1 / δ = 2 * (1 / (2 * δ)) := by field_simp [hδ0.ne']
            linarith [hinv_big, h12]
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
          calc ‖causalFT f a‖ / |a - ω| ≤ M / (1 / (2 * δ)) :=
                div_le_div₀ hM (hF_bound a) (by positivity) hlb
            _ = 2 * M * δ := by field_simp [hδ0.ne']
        calc ‖∫ a in S2, g a‖
            ≤ (2 * M * δ) * (volume S2).toReal :=
              norm_setIntegral_le_of_norm_le_const
                ((measure_mono (fun a ha => ha.1.1)).trans_lt hsym_fin) hpt
          _ ≤ (2 * M * δ) * (2 * |ω|) := mul_le_mul_of_nonneg_left hvol (by positivity)
          _ = 4 * M * |ω| * δ := by ring
      calc ‖(∫ a in S1, g a) + ∫ a in S2, g a‖
          ≤ ‖∫ a in S1, g a‖ + ‖∫ a in S2, g a‖ := norm_add_le _ _
        _ ≤ 4 * M / |ω| * δ + 4 * M * |ω| * δ := add_le_add hboundS1 hboundS2
        _ = (4 * M / |ω| + 4 * M * |ω|) * δ := by ring
    calc ‖(∫ a in pvRegion ω δ \ symRegion ω δ, g a) -
            ∫ a in symRegion ω δ \ pvRegion ω δ, g a‖
        ≤ ‖∫ a in pvRegion ω δ \ symRegion ω δ, g a‖ +
          ‖∫ a in symRegion ω δ \ pvRegion ω δ, g a‖ := norm_sub_le _ _
      _ ≤ 2 * M * |ω| * δ + (4 * M / |ω| + 4 * M * |ω|) * δ := add_le_add hterm1 hterm2
      _ = C * δ := by dsimp only [C]; ring

private lemma hasHilbert_causalFT (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Ioi 0)) (ω : ℝ) :
    HasHilbert (fun a => (causalFT f a).re) ω (causalFT f ω).im ∧
    HasHilbert (fun a => (causalFT f a).im) ω (-(causalFT f ω).re) := by
  have hF_cont : Continuous (fun a : ℝ => causalFT f a) := continuous_causalFT_real f hf
  have hint_complex : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun a : ℝ => causalFT f a / ((a - ω : ℝ) : ℂ)) (pvRegion ω δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    set M : ℝ := ∫ τ in Set.Ioi (0 : ℝ), ‖f τ‖
    have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    have hfin : volume (pvRegion ω δ) < ⊤ := by
      have hsub : pvRegion ω δ ⊆ Set.Ioo (-(1 / δ)) (1 / δ) := fun a ha => abs_lt.mp ha.2.2
      exact (measure_mono hsub).trans_lt measure_Ioo_lt_top
    have hdom : IntegrableOn (fun _ : ℝ => M / δ) (pvRegion ω δ) :=
      integrableOn_const hfin.ne
    have hmeas : AEStronglyMeasurable (fun a : ℝ => causalFT f a / ((a - ω : ℝ) : ℂ))
        (volume.restrict (pvRegion ω δ)) := by
      have h1 : AEStronglyMeasurable (fun a : ℝ => causalFT f a) (volume.restrict (pvRegion ω δ)) :=
        hF_cont.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun a : ℝ => (((a - ω : ℝ) : ℂ))⁻¹)
          (volume.restrict (pvRegion ω δ)) :=
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).measurable.inv.aestronglyMeasurable
      exact (h1.mul h2).congr (Filter.Eventually.of_forall fun a => by simp [div_eq_mul_inv])
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_pvRegion ω δ)] with a ha
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div₀ hM (norm_causalFT_le f hf (by simp : ((a : ℂ)).im ≤ 0)) hδ ha.1.le
  have hlim_complex : Tendsto
      (fun δ : ℝ => (1 / Real.pi : ℂ) * ∫ a in pvRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I * causalFT f ω)) := by
    have hdiff := (tendsto_pvRegion_sub_symRegion f hf ω).const_mul (1 / Real.pi : ℂ)
    rw [mul_zero] at hdiff
    have hsum := hdiff.add (tendsto_symRegion_hilbert f hf ω)
    rw [zero_add] at hsum
    refine hsum.congr fun δ => ?_
    ring
  have hre_div : ∀ a : ℝ, (causalFT f a / ((a - ω : ℝ) : ℂ)).re = (causalFT f a).re / (a - ω) :=
    fun a => Complex.div_ofReal_re (causalFT f a) (a - ω)
  have him_div : ∀ a : ℝ, (causalFT f a / ((a - ω : ℝ) : ℂ)).im = (causalFT f a).im / (a - ω) :=
    fun a => Complex.div_ofReal_im (causalFT f a) (a - ω)
  constructor
  · constructor
    · filter_upwards [hint_complex] with δ hδ
      exact (Complex.reCLM.integrable_comp hδ).congr (Filter.Eventually.of_forall fun a => hre_div a)
    · have hlim_re := (Complex.continuous_re.tendsto (-Complex.I * causalFT f ω)).comp hlim_complex
      have hval : (-Complex.I * causalFT f ω).re = (causalFT f ω).im := by
        simp [Complex.mul_re]
      rw [hval] at hlim_re
      refine hlim_re.congr' ?_
      filter_upwards [hint_complex] with δ hδ
      dsimp only [Function.comp_apply, hilbertTrunc]
      have h1 : ((1 / Real.pi : ℂ) * ∫ a in pvRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ)).re =
          1 / Real.pi * (∫ a in pvRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ)).re := by
        have hpi : ((1 / Real.pi : ℝ) : ℂ) = (1 / Real.pi : ℂ) := by push_cast; rfl
        rw [← hpi, Complex.re_ofReal_mul]
      rw [h1, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hδ]
      congr 1
      refine setIntegral_congr_fun (measurableSet_pvRegion ω δ) fun a _ => ?_
      exact hre_div a
  · constructor
    · filter_upwards [hint_complex] with δ hδ
      exact (Complex.imCLM.integrable_comp hδ).congr (Filter.Eventually.of_forall fun a => him_div a)
    · have hlim_im := (Complex.continuous_im.tendsto (-Complex.I * causalFT f ω)).comp hlim_complex
      have hval : (-Complex.I * causalFT f ω).im = -(causalFT f ω).re := by
        simp [Complex.mul_im]
      rw [hval] at hlim_im
      refine hlim_im.congr' ?_
      filter_upwards [hint_complex] with δ hδ
      dsimp only [Function.comp_apply, hilbertTrunc]
      have h1 : ((1 / Real.pi : ℂ) * ∫ a in pvRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ)).im =
          1 / Real.pi * (∫ a in pvRegion ω δ, causalFT f a / ((a - ω : ℝ) : ℂ)).im := by
        have hpi : ((1 / Real.pi : ℝ) : ℂ) = (1 / Real.pi : ℂ) := by push_cast; rfl
        rw [← hpi, Complex.im_ofReal_mul]
      rw [h1, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hδ]
      congr 1
      refine setIntegral_congr_fun (measurableSet_pvRegion ω δ) fun a _ => ?_
      exact him_div a

/-! ### Main Theorem -/

theorem solution (sigmaInf DeltaE : ℝ → ℝ)
    (hint : IntegrableOn (fun t => sigmaInf t * DeltaE t) (Set.Ioi 0)) :
    (∀ ω : ℂ, ω.im < 0 → IntegrableOn
        (fun τ : ℝ => ((sigmaInf τ * DeltaE τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ω * τ)))
        (Set.Ioi 0)) ∧
    (∀ ω : ℂ, ω.im < 0 → Tendsto (fun δ : ℝ => ∫ τ in Set.Ioo δ (1 / δ),
        ((sigmaInf τ * DeltaE τ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ)))
        (𝓝[>] 0) (𝓝 (condDev (fun t => sigmaInf t * DeltaE t) ω))) ∧
    (∀ ω' : ℝ, Tendsto (fun y : ℝ => condDev (fun t => sigmaInf t * DeltaE t) ((ω' : ℂ) + y * Complex.I)) atBot (𝓝 0)) ∧
    (∀ ω : ℝ, (condDev (fun t => sigmaInf t * DeltaE t) ((-ω : ℝ) : ℂ)).re = (condDev (fun t => sigmaInf t * DeltaE t) ω).re ∧
      (condDev (fun t => sigmaInf t * DeltaE t) ((-ω : ℝ) : ℂ)).im = -(condDev (fun t => sigmaInf t * DeltaE t) ω).im) ∧
    (∀ ω : ℝ, HasHilbert (fun a => (condDev (fun t => sigmaInf t * DeltaE t) a).re) ω (condDev (fun t => sigmaInf t * DeltaE t) ω).im ∧
      HasHilbert (fun a => (condDev (fun t => sigmaInf t * DeltaE t) a).im) ω (-(condDev (fun t => sigmaInf t * DeltaE t) ω).re)) ∧
    (∀ sigmaInf' DeltaE' : ℝ → ℝ, IntegrableOn (fun t => sigmaInf' t * DeltaE' t) (Set.Ioi 0) →
      ((∀ a : ℝ, (condDev (fun t => sigmaInf' t * DeltaE' t) a).re = (condDev (fun t => sigmaInf t * DeltaE t) a).re) →
        ∀ ω : ℝ, (condDev (fun t => sigmaInf' t * DeltaE' t) ω).im = (condDev (fun t => sigmaInf t * DeltaE t) ω).im) ∧
      ((∀ a : ℝ, (condDev (fun t => sigmaInf' t * DeltaE' t) a).im = (condDev (fun t => sigmaInf t * DeltaE t) a).im) →
        ∀ ω : ℝ, (condDev (fun t => sigmaInf' t * DeltaE' t) ω).re = (condDev (fun t => sigmaInf t * DeltaE t) ω).re)) := by
  set f : ℝ → ℝ := fun t => sigmaInf t * DeltaE t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    exact integrableOn_causalFT_integrand f hint hω.le
  · intro ω hω
    unfold condDev causalFT
    have hrew : (fun δ : ℝ => ∫ τ in Set.Ioo δ (1 / δ),
          (f τ : ℂ) * Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun δ : ℝ => ∫ τ in Set.Ioi (0 : ℝ),
          (Set.Ioo δ (1 / δ)).indicator
            (fun τ : ℝ => (f τ : ℂ) * Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))) τ) := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
      have hsub : Set.Ioo δ (1 / δ) ∩ Set.Ioi 0 = Set.Ioo δ (1 / δ) :=
        Set.inter_eq_left.mpr (fun x hx => lt_trans hδ hx.1)
      rw [hsub]
    refine Filter.Tendsto.congr' hrew.symm ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun τ : ℝ => ‖f τ‖) ?_ ?_ hint.norm ?_
    · refine Filter.Eventually.of_forall fun δ => ?_
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      by_cases hmem : τ ∈ Set.Ioo δ (1 / δ)
      · rw [Set.indicator_of_mem hmem]
        have him : (ω - Complex.I * (δ : ℂ)).im ≤ 0 := by
          simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
          linarith
        calc ‖(f τ : ℂ) * Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))‖
            = ‖f τ‖ * ‖Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))‖ := by
              rw [norm_mul, Complex.norm_real]
          _ ≤ ‖f τ‖ * 1 := by
              gcongr
              exact norm_exp_neg_I_mul_of_im_nonpos him hτ
          _ = ‖f τ‖ := mul_one _
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact norm_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have hlim : Tendsto (fun δ : ℝ =>
            (f τ : ℂ) * Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ)))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((f τ : ℂ) * Complex.exp (-(Complex.I * ω * τ)))) := by
        have hc : Continuous (fun δ : ℝ =>
            (f τ : ℂ) * Complex.exp (-(Complex.I * (ω - Complex.I * δ) * τ))) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      have hpos : 0 < min τ (1 / τ) := lt_min hτ (one_div_pos.mpr hτ)
      filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
      have hmem : τ ∈ Set.Ioo δ (1 / δ) := by
        refine ⟨lt_of_lt_of_le hδ.2 (min_le_left _ _), ?_⟩
        rw [lt_one_div hτ hδ.1]
        exact lt_of_lt_of_le hδ.2 (min_le_right _ _)
      rw [Set.indicator_of_mem hmem]
  · intro ω'
    unfold condDev causalFT
    have hzero : (0 : ℂ) = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℂ) := by simp
    rw [hzero]
    refine tendsto_integral_filter_of_dominated_convergence (fun τ : ℝ => ‖f τ‖) ?_ ?_ hint.norm ?_
    · refine Filter.Eventually.of_forall fun y => ?_
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
    · filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      have him : ((ω' : ℂ) + y * Complex.I).im ≤ 0 := by simp [hy]
      calc ‖(f τ : ℂ) * Complex.exp (-(Complex.I * ((ω' : ℂ) + y * Complex.I) * τ))‖
          = ‖f τ‖ * ‖Complex.exp (-(Complex.I * ((ω' : ℂ) + y * Complex.I) * τ))‖ := by
            rw [norm_mul, Complex.norm_real]
        _ ≤ ‖f τ‖ * 1 := by
            gcongr
            exact norm_exp_neg_I_mul_of_im_nonpos him hτ
        _ = ‖f τ‖ := mul_one _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ y : ℝ, ‖(f τ : ℂ) * Complex.exp (-(Complex.I * ((ω' : ℂ) + y * Complex.I) * τ))‖ =
          ‖f τ‖ * Real.exp (y * τ) := by
        intro y
        have hre : (-(Complex.I * ((ω' : ℂ) + (y : ℂ) * Complex.I) * (τ : ℂ))).re = y * τ := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [norm_mul, Complex.norm_real, Complex.norm_exp, hre]
      simp_rw [hnorm]
      have hexp : Tendsto (fun y : ℝ => Real.exp (y * τ)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_mul_const hτ tendsto_id)
      simpa using hexp.const_mul ‖f τ‖
  · intro ω
    unfold condDev
    have h := causalFT_neg_real f ω
    rw [h, Complex.conj_re, Complex.conj_im]
    exact ⟨rfl, rfl⟩
  · intro ω
    unfold condDev
    exact hasHilbert_causalFT f hint ω
  · intro sigmaInf' DeltaE' hint'
    set f' : ℝ → ℝ := fun t => sigmaInf' t * DeltaE' t
    constructor
    · intro hre ω
      have h1 := (hasHilbert_causalFT f hint ω).1
      have h2 := (hasHilbert_causalFT f' hint' ω).1
      have h2' : HasHilbert (fun a => (causalFT f a).re) ω (causalFT f' ω).im := by
        have hfun : (fun a : ℝ => (causalFT f' a).re) = (fun a : ℝ => (causalFT f a).re) :=
          funext hre
        rwa [hfun] at h2
      exact tendsto_nhds_unique h2'.2 h1.2
    · intro him ω
      have h1 := (hasHilbert_causalFT f hint ω).2
      have h2 := (hasHilbert_causalFT f' hint' ω).2
      have h2' : HasHilbert (fun a => (causalFT f a).im) ω (-(causalFT f' ω).re) := by
        have hfun : (fun a : ℝ => (causalFT f' a).im) = (fun a : ℝ => (causalFT f a).im) :=
          funext him
        rwa [hfun] at h2
      have heq := tendsto_nhds_unique h2'.2 h1.2
      unfold condDev
      linarith
