-- Prove2me | solution 1 for FractionalTorusHeatTrace.stableSubordinator_density_gevrey_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T14:12:15.421024+00:00
-- url     : https://prove2.me/submissions/6a811a7f-ffd7-42af-9c6a-3375b26ac806

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Theorems.hex_92.hex_cc.Thm_FractionalTorusHeatTrace_stableSubordinator_fourier_density_and_ray_rotation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Lift a real `HasDerivAt` through `Complex.ofReal : ℝ → ℂ`. -/
private lemma hasDerivAt_ofReal_comp_8B {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).hasDerivAt
  simpa [Function.comp_def] using h

/-- Chain rule for `Complex.exp ∘ g` with real variable `g : ℝ → ℂ`. -/
private lemma hasDerivAt_cexp_comp_real_8B {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ => Complex.exp (g t)) (Complex.exp (g x) * g') x := by
  have h1 : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (g x))).restrictScalars ℝ)
      (g x) :=
    (Complex.hasDerivAt_exp (g x)).hasFDerivAt.restrictScalars ℝ
  have h2 := (h1.comp x hg.hasFDerivAt).hasDerivAt
  refine h2.congr_deriv ?_
  simp [mul_comm]

/-- Euler's formula for `exp (I * x)` with real `x`. -/
private lemma cexp_mul_I_real_8B (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Euler's formula for `exp (-I * x)` with real `x`. -/
private lemma cexp_neg_I_mul_real_8B (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  rw [show -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) by push_cast; ring,
    cexp_mul_I_real_8B, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Real-valued MVT constancy on `[a, b]` lifted to `ℂ`. -/
private lemma complex_eq_of_continuousOn_Icc_hasDerivAt_zero_8B
    {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  have hre : (f b).re = (f a).re := by
    have hcont_re : ContinuousOn (fun x => (f x).re) (Set.Icc a b) :=
      Complex.continuous_re.comp_continuousOn hcont
    have hderiv_re : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (f t).re) 0 x := by
      intro x hx
      have h := (Complex.reCLM.hasFDerivAt.comp x (hderiv x hx).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using h
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (f t).re)
      (fun _ => (0 : ℝ)) hab hcont_re hderiv_re
    have h0 : ((f b).re - (f a).re) / (b - a) = 0 := hslope.symm
    have hsub : (f b).re - (f a).re = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  have him : (f b).im = (f a).im := by
    have hcont_im : ContinuousOn (fun x => (f x).im) (Set.Icc a b) :=
      Complex.continuous_im.comp_continuousOn hcont
    have hderiv_im : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (f t).im) 0 x := by
      intro x hx
      have h := (Complex.imCLM.hasFDerivAt.comp x (hderiv x hx).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using h
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => (f t).im)
      (fun _ => (0 : ℝ)) hab hcont_im hderiv_im
    have h0 : ((f b).im - (f a).im) / (b - a) = 0 := hslope.symm
    have hsub : (f b).im - (f a).im = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  exact Complex.ext hre him

/-- Indexing shift `∑ m ∈ Finset.Icc 1 M, g m = ∑ m ∈ Finset.range M, g (m + 1)`. -/
private lemma sum_Icc_one_eq_sum_range_succ_8B {β : Type*} [AddCommMonoid β]
    (g : ℕ → β) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, g m = ∑ m ∈ Finset.range M, g (m + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hset : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnot, add_comm]

/-- Euler reflection identity for all `x > 0` (including positive integers where both sides are `0`):
`Γ(1 + x) * sin(π x) / π = -(Γ(-x))⁻¹`. -/
private lemma gamma_reflection_neg_inv_8B (x : ℝ) (hx : 0 < x) :
    Real.Gamma (1 + x) * Real.sin (Real.pi * x) / Real.pi = -(Real.Gamma (-x))⁻¹ := by
  by_cases hsin : Real.sin (Real.pi * x) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hxk : x = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hk_pos : 0 < k := by
      have h0 : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast h0
    have hk_nat : x = (k.toNat : ℝ) := by
      rw [hxk]; exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm
    rw [hsin, mul_zero, zero_div, hk_nat, Real.Gamma_neg_nat_eq_zero, inv_zero, neg_zero]
  · have href := Real.Gamma_mul_Gamma_one_sub (-x)
    rw [show (1 : ℝ) - (-x) = 1 + x by ring, mul_neg, Real.sin_neg] at href
    have hΓne : Real.Gamma (-x) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at href
      have hne : Real.pi / -Real.sin (Real.pi * x) ≠ 0 :=
        div_ne_zero Real.pi_ne_zero (neg_ne_zero.mpr hsin)
      exact hne href.symm
    have hΓ1 : Real.Gamma (1 + x) = -(Real.pi / (Real.sin (Real.pi * x) * Real.Gamma (-x))) := by
      have h1 : Real.Gamma (-x) * Real.Gamma (1 + x) = -(Real.pi / Real.sin (Real.pi * x)) := by
        rw [div_neg] at href; exact href
      have h2 : Real.Gamma (1 + x) = -(Real.pi / Real.sin (Real.pi * x)) / Real.Gamma (-x) :=
        eq_div_of_mul_eq hΓne (by linarith)
      rw [h2, neg_div, div_div]
    rw [hΓ1]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

/-- Integrability of `x ↦ exp (-x) * x^(s - 1)` on `(0, ∞)` for `s > 0`. -/
private lemma integrableOn_gamma_integrand_8B (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) volume :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ => x ^ (s - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hx0.le (s - 1)]
  have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (s + 1)
    have hdom : IntegrableOn (fun x : ℝ => (N.factorial : ℝ) * x ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        (N.factorial : ℝ)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx1 : 1 ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))]
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg i.factorial))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    calc
      Real.exp (-x) * x ^ (s - 1)
          ≤ ((N.factorial : ℝ) / x ^ N) * x ^ (s - 1) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hx0.le (s - 1))
      _ = (N.factorial : ℝ) * (x ^ (s - 1) / x ^ (N : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = (N.factorial : ℝ) * x ^ (s - 1 - (N : ℝ)) := by
            rw [← Real.rpow_sub hx0]
      _ ≤ (N.factorial : ℝ) * x ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (Nat.cast_nonneg N.factorial)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hint_Ioc.union hint_Ioi

private lemma lintegral_gamma_integrand_8B (s : ℝ) (hs : 0 < s) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s) := by
  rw [Real.Gamma_eq_integral hs]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_gamma_integrand_8B s hs)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have hx0 : 0 < x := hx
      exact mul_nonneg (Real.exp_pos (-x)).le (Real.rpow_nonneg hx0.le (s - 1)))).symm

/-- Scaled real Gamma integral: for `s > 0` and `c > 0`,
`∫ x in (0, ∞), exp (-c * x) * x^(s - 1) = Γ(s) * c^(-s)`. -/
private lemma integral_exp_neg_mul_rpow_8B (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) volume ∧
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) = Real.Gamma s * c ^ (-s) := by
  have himg : (fun x : ℝ => c * x) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 < x := hx
      exact mul_pos hc hx0
    · intro hy
      have hy0 : 0 < y := hy
      exact ⟨y / c, div_pos hy0 hc, mul_div_cancel₀ y hc.ne'⟩
  have hf' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => c * u) c (Set.Ioi 0) x := by
    intro x _
    exact ((hasDerivAt_id x).const_mul c).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : Set.InjOn (fun x : ℝ => c * x) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => mul_left_cancel₀ hc.ne' h
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun y : ℝ => ENNReal.ofReal (Real.exp (-y) * y ^ (s - 1)))
  rw [himg, lintegral_gamma_integrand_8B s hs] at hjac
  have hstep :
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal |c| * ENNReal.ofReal (Real.exp (-(c * x)) * (c * x) ^ (s - 1)) =
      ENNReal.ofReal (c ^ s) *
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) * x ^ (s - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx0 : 0 < x := hx
    dsimp only
    rw [abs_of_pos hc, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le s),
      Real.mul_rpow hc.le hx0.le, neg_mul]
    congr 1
    have hcp : c * c ^ (s - 1) = c ^ s := by
      conv_lhs => lhs; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc, show (1 : ℝ) + (s - 1) = s by ring]
    calc
      c * (Real.exp (-(c * x)) * (c ^ (s - 1) * x ^ (s - 1)))
          = (c * c ^ (s - 1)) * (Real.exp (-(c * x)) * x ^ (s - 1)) := by ring
      _ = c ^ s * (Real.exp (-(c * x)) * x ^ (s - 1)) := by rw [hcp]
  rw [hstep] at hjac
  have hlint :
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s * c ^ (-s)) := by
    have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (c ^ (-s)) * z) hjac.symm
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le (-s)),
      ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le (-s)), mul_comm (c ^ (-s))] at hmul
    exact hmul
  have hnonneg : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ Real.exp (-c * x) * x ^ (s - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have hx0 : 0 < x := hx
      exact mul_nonneg (Real.exp_pos (-c * x)).le (Real.rpow_nonneg hx0.le (s - 1))
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
    refine ⟨((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) = Real.Gamma s * c ^ (-s) := by
    have h := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [hlint] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
      (mul_nonneg (Real.Gamma_pos_of_pos hs).le (Real.rpow_nonneg hc.le (-s)))).mp h
  exact ⟨hint, hval⟩

/-- Decay `r^s * exp (-c * r) → 0` as `r → +∞` for `s ≥ 0` and `c > 0`. -/
private lemma tendsto_rpow_mul_exp_neg_mul_atTop_8B (s c : ℝ) (_hs : 0 ≤ s) (hc : 0 < c) :
    Tendsto (fun r : ℝ => r ^ s * Real.exp (-c * r)) atTop (nhds 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (s + 1)
  have hupper : Tendsto (fun r : ℝ => ((N.factorial : ℝ) / c ^ N) * r⁻¹) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul ((N.factorial : ℝ) / c ^ N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    exact mul_nonneg (Real.rpow_nonneg hr0.le s) (Real.exp_pos (-c * r)).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    set x : ℝ := c * r
    have hx0 : 0 < x := mul_pos hc hr0
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i : ℕ => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg i.factorial))
        (Finset.mem_range.mpr (Nat.lt_succ_self N))
      exact hterm.trans hsum
    have hexp_le : Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
      rw [Real.exp_neg]
      have hpos : 0 < x ^ N / (N.factorial : ℝ) :=
        div_pos (pow_pos hx0 N) (Nat.cast_pos.mpr (Nat.factorial_pos N))
      simpa [inv_div] using inv_anti₀ hpos hexp_ge
    have hneg_eq : Real.exp (-c * r) = Real.exp (-x) := by dsimp [x]; congr 1; ring
    rw [hneg_eq]
    calc
      r ^ s * Real.exp (-x)
          ≤ r ^ s * ((N.factorial : ℝ) / (c * r) ^ N) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hr0.le s)
      _ = ((N.factorial : ℝ) / c ^ N) * (r ^ s / r ^ (N : ℝ)) := by
            rw [mul_pow, Real.rpow_natCast]; ring
      _ = ((N.factorial : ℝ) / c ^ N) * r ^ (s - (N : ℝ)) := by
            rw [← Real.rpow_sub hr0]
      _ ≤ ((N.factorial : ℝ) / c ^ N) * r ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
              (div_nonneg (Nat.cast_nonneg N.factorial) (pow_nonneg hc.le N))
      _ = ((N.factorial : ℝ) / c ^ N) * r⁻¹ := by rw [Real.rpow_neg_one]

/-- Rotated complex Gamma integral: for `s ≥ 1`, `u > 0`, and `0 ≤ ψ < π / 2`,
`∫ r in (0, ∞), exp (-u * r * exp (I * ψ)) * r^(s - 1) = Γ(s) * u^(-s) * exp (-I * s * ψ)`. -/
private lemma rotated_gamma_integral_8B
    (s u ψ : ℝ) (hs : 1 ≤ s) (hu : 0 < u) (hψ0 : 0 ≤ ψ) (hψpi : ψ < Real.pi / 2) :
    IntegrableOn (fun r : ℝ =>
      Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))) *
        ((r ^ (s - 1) : ℝ) : ℂ)) (Set.Ioi 0) volume ∧
    ∫ r in Set.Ioi (0 : ℝ),
      Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))) *
        ((r ^ (s - 1) : ℝ) : ℂ) =
      ((Real.Gamma s * u ^ (-s) : ℝ) : ℂ) * Complex.exp (-Complex.I * ((s * ψ : ℝ) : ℂ)) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  let cψ : ℝ := Real.cos ψ
  have hcψ_pos : 0 < cψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψpi⟩
  let F : ℝ → ℝ → ℂ := fun φ r =>
    Complex.exp (Complex.I * ((s * φ : ℝ) : ℂ)) *
      Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
      ((r ^ (s - 1) : ℝ) : ℂ)
  have hF_meas : ∀ φ : ℝ, AEStronglyMeasurable (F φ) (volume.restrict (Set.Ioi 0)) := by
    intro φ
    refine ((measurable_const.mul (Complex.continuous_exp.measurable.comp
      ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).neg)).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const (s - 1)))).aestronglyMeasurable
  have hnorm_F : ∀ φ ∈ Set.Icc (0 : ℝ) ψ, ∀ r ∈ Set.Ioi (0 : ℝ),
      ‖F φ r‖ ≤ Real.exp (-(u * cψ) * r) * r ^ (s - 1) := by
    intro φ hφ r hr
    have hr0 : 0 < r := hr
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr0.le (s - 1))]
    have hre1 : (Complex.I * ((s * φ : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
    have hre2 : (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re =
        -u * r * Real.cos φ := by
      rw [cexp_mul_I_real_8B]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre1, Real.exp_zero, one_mul, hre2]
    have hcos_ge : cψ ≤ Real.cos φ := by
      refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hφ.2
      · exact ⟨hφ.1, by linarith [hφ.2, hψpi, Real.pi_pos]⟩
      · exact ⟨hψ0, by linarith [hψpi, Real.pi_pos]⟩
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hr0.le (s - 1))
    nlinarith [mul_pos hu hr0]
  have hdom0 : IntegrableOn (fun r : ℝ => Real.exp (-(u * cψ) * r) * r ^ (s - 1))
      (Set.Ioi 0) volume :=
    (integral_exp_neg_mul_rpow_8B s (u * cψ) hs0 (mul_pos hu hcψ_pos)).1
  have hF_int_ψ : IntegrableOn (F ψ) (Set.Ioi 0) volume :=
    hdom0.mono' (hF_meas ψ) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
      hnorm_F ψ ⟨hψ0, le_rfl⟩ r hr)
  have hbase_int : IntegrableOn (fun r : ℝ =>
      Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))) *
        ((r ^ (s - 1) : ℝ) : ℂ)) (Set.Ioi 0) volume := by
    refine (hF_int_ψ.const_mul (Complex.exp (-Complex.I * ((s * ψ : ℝ) : ℂ)))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
    dsimp [F]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add,
      show -Complex.I * ((s * ψ : ℝ) : ℂ) + Complex.I * ((s * ψ : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero, one_mul]
  refine ⟨hbase_int, ?_⟩
  let J : ℝ → ℂ := fun φ => ∫ r in Set.Ioi (0 : ℝ), F φ r
  have hJ0 : J 0 = ((Real.Gamma s * u ^ (-s) : ℝ) : ℂ) := by
    dsimp [J, F]
    have hrew : ∀ r ∈ Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ((s * 0 : ℝ) : ℂ)) *
          Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))) *
          ((r ^ (s - 1) : ℝ) : ℂ) =
        ((Real.exp (-u * r) * r ^ (s - 1) : ℝ) : ℂ) := by
      intro r _
      simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one,
        Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    simp only [Complex.ofReal_zero] at hrew
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_complex_ofReal,
      (integral_exp_neg_mul_rpow_8B s u hs0 hu).2]
  have hJψ_eq : J ψ = J 0 := by
    rcases hψ0.eq_or_lt with rfl | hψ_pos
    · rfl
    -- Continuity of `J` on `[0, ψ]`
    have hJ_cont : ContinuousOn J (Set.Icc 0 ψ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_of_dominated
        (F := fun φ : Set.Icc (0 : ℝ) ψ => F φ.1)
        (bound := fun r => Real.exp (-(u * cψ) * r) * r ^ (s - 1))
        (fun φ => hF_meas φ.1)
        (fun φ => ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => hnorm_F φ.1 φ.2 r hr)
        hdom0
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_)
      have hcont_φ : Continuous (fun φ : ℝ => F φ r) := by
        dsimp [F]
        refine ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.mul continuous_id)))).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).neg))).mul continuous_const
      exact hcont_φ.comp continuous_subtype_val
    -- Zero derivative of `J` on `(0, ψ)`
    have hJ_deriv : ∀ φ ∈ Set.Ioo (0 : ℝ) ψ, HasDerivAt J 0 φ := by
      intro φ hφ
      let F' : ℝ → ℝ → ℂ := fun χ r =>
        (Complex.I * (s : ℂ) - Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (χ : ℂ))) *
          F χ r
      have hdiff_F : ∀ (r χ : ℝ), HasDerivAt (fun t : ℝ => F t r) (F' χ r) χ := by
        intro r χ
        have hχ : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) χ :=
          hasDerivAt_ofReal_comp_8B (hasDerivAt_id χ)
        have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((s * t : ℝ) : ℂ))
            (Complex.I * (s : ℂ)) χ := by
          have hs_t : HasDerivAt (fun t : ℝ => s * t) s χ := by
            simpa using (hasDerivAt_id χ).const_mul s
          exact ((hasDerivAt_ofReal_comp_8B hs_t).const_mul Complex.I).congr_deriv (by ring)
        have he1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((s * t : ℝ) : ℂ)))
            (Complex.exp (Complex.I * ((s * χ : ℝ) : ℂ)) * (Complex.I * (s : ℂ))) χ :=
          hasDerivAt_cexp_comp_real_8B h1
        have he_iχ : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
            (Complex.exp (Complex.I * (χ : ℂ)) * Complex.I) χ :=
          hasDerivAt_cexp_comp_real_8B ((hχ.const_mul Complex.I).congr_deriv (by ring))
        have h2 : HasDerivAt (fun t : ℝ => -((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
            (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (χ : ℂ))) χ :=
          ((he_iχ.const_mul ((u : ℂ) * (r : ℂ))).neg).congr_deriv (by ring)
        have he2 := hasDerivAt_cexp_comp_real_8B h2
        have hprod := (he1.mul he2).mul_const ((r ^ (s - 1) : ℝ) : ℂ)
        exact hprod.congr_deriv (by dsimp [F', F]; ring)
      let bound : ℝ → ℝ := fun r =>
        s * (Real.exp (-(u * cψ) * r) * r ^ (s - 1)) +
        u * (Real.exp (-(u * cψ) * r) * r ^ ((s + 1) - 1))
      have hbound_int : IntegrableOn bound (Set.Ioi 0) volume :=
        (hdom0.const_mul s).add
          ((integral_exp_neg_mul_rpow_8B (s + 1) (u * cψ) (by linarith) (mul_pos hu hcψ_pos)).1.const_mul u)
      have hF'_meas : AEStronglyMeasurable (F' φ) (volume.restrict (Set.Ioi 0)) := by
        refine (measurable_const.sub
          ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)).aestronglyMeasurable.mul
          (hF_meas φ)
      have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
        (s := Set.Ioo 0 ψ) (isOpen_Ioo.mem_nhds hφ)
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hφ) fun χ _ => hF_meas χ)
        (hdom0.mono' (hF_meas φ) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
          hnorm_F φ ⟨hφ.1.le, hφ.2.le⟩ r hr))
        hF'_meas
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr χ hχ => by
          have hr0 : 0 < r := hr
          dsimp [F', bound]
          rw [norm_mul]
          have he_norm : ‖Complex.exp (Complex.I * (χ : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp [Complex.mul_re]
          have htri : ‖Complex.I * (s : ℂ) -
              Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (χ : ℂ))‖ ≤ s + u * r := by
            calc
              ‖Complex.I * (s : ℂ) -
                  Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (χ : ℂ))‖
                  ≤ ‖Complex.I * (s : ℂ)‖ +
                    ‖Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (χ : ℂ))‖ :=
                    norm_sub_le _ _
              _ = s + u * r := by
                    simp only [norm_mul, Complex.norm_I, one_mul, he_norm, mul_one,
                      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, abs_of_pos hu,
                      abs_of_pos hr0]
          have h1 := mul_le_mul htri (hnorm_F χ ⟨hχ.1.le, hχ.2.le⟩ r hr)
            (norm_nonneg (F χ r)) (by positivity)
          have hr_pow : r * r ^ (s - 1) = r ^ ((s + 1) - 1) := by
            conv_lhs => lhs; rw [← Real.rpow_one r]
            rw [← Real.rpow_add hr0]
            congr 1; ring
          calc
            ‖Complex.I * (s : ℂ) -
                Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (χ : ℂ))‖ * ‖F χ r‖
                ≤ (s + u * r) * (Real.exp (-(u * cψ) * r) * r ^ (s - 1)) := h1
            _ = s * (Real.exp (-(u * cψ) * r) * r ^ (s - 1)) +
                u * (Real.exp (-(u * cψ) * r) * (r * r ^ (s - 1))) := by ring
            _ = s * (Real.exp (-(u * cψ) * r) * r ^ (s - 1)) +
                u * (Real.exp (-(u * cψ) * r) * r ^ ((s + 1) - 1)) := by rw [hr_pow])
        hbound_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ χ _ => hdiff_F r χ)
      -- Antiderivative `G₀ r = I * exp (I * s * φ) * exp (-u * r * exp (I * φ)) * r^s`
      let G₀ : ℝ → ℂ := fun r =>
        Complex.I * Complex.exp (Complex.I * ((s * φ : ℝ) : ℂ)) *
          Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) *
          ((r ^ s : ℝ) : ℂ)
      have hG₀_deriv : ∀ r : ℝ, 0 < r → HasDerivAt G₀ (F' φ r) r := by
        intro r hr0
        have hr1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) r :=
          hasDerivAt_ofReal_comp_8B (hasDerivAt_id r)
        have harg : HasDerivAt
            (fun x : ℝ => -((u : ℂ) * (x : ℂ) * Complex.exp (Complex.I * (φ : ℂ))))
            (-((u : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) r := by
          have h1 := ((hr1.const_mul (u : ℂ)).mul_const (Complex.exp (Complex.I * (φ : ℂ)))).neg
          exact h1.congr_deriv (by ring)
        have hexp := hasDerivAt_cexp_comp_real_8B harg
        have hpow : HasDerivAt (fun x : ℝ => ((x ^ s : ℝ) : ℂ)) ((s * r ^ (s - 1) : ℝ) : ℂ) r :=
          hasDerivAt_ofReal_comp_8B (Real.hasDerivAt_rpow_const (p := s) (Or.inl hr0.ne'))
        have hprod := (hexp.const_mul (Complex.I * Complex.exp (Complex.I * ((s * φ : ℝ) : ℂ)))).mul hpow
        refine hprod.congr_deriv ?_
        have hr_pow : ((r ^ s : ℝ) : ℂ) = (r : ℂ) * ((r ^ (s - 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          conv_rhs => lhs; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr0, show (1 : ℝ) + (s - 1) = s by ring]
        dsimp [F', F]
        rw [hr_pow]
        push_cast
        ring
      have hG₀_norm : ∀ r : ℝ, 0 < r → ‖G₀ r‖ ≤ r ^ s * Real.exp (-(u * cψ) * r) := by
        intro r hr0
        dsimp [G₀]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp,
          Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hr0.le s)]
        have hre1 : (Complex.I * ((s * φ : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
        have hre2 : (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))).re =
            -u * r * Real.cos φ := by
          rw [cexp_mul_I_real_8B]
          simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.add_re,
            Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [hre1, Real.exp_zero, one_mul, hre2, mul_comm]
        have hcos_ge : cψ ≤ Real.cos φ := by
          refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hφ.2.le
          · exact ⟨hφ.1.le, by linarith [hφ.2, hψpi, Real.pi_pos]⟩
          · exact ⟨hψ0, by linarith [hψpi, Real.pi_pos]⟩
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_pos hu hr0]))
          (Real.rpow_nonneg hr0.le s)
      have hzero_int : ∫ r in Set.Ioi (0 : ℝ), F' φ r = 0 := by
        have hInt_F' : IntegrableOn (F' φ) (Set.Ioi 0) volume := hparam.1
        have htend_lhs : Tendsto (fun n : ℕ => ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), F' φ r)
            atTop (nhds (∫ r in Set.Ioi (0 : ℝ), F' φ r)) := by
          have hrew : ∀ n : ℕ, ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), F' φ r =
              ∫ r in Set.Ioi (0 : ℝ),
                (Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)).indicator (F' φ) r := by
            intro n
            have hle : ((n : ℝ) + 2)⁻¹ ≤ (n : ℝ) + 2 := by
              have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              linarith [inv_le_one_of_one_le₀ h1]
            have hinter : Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) ∩ Set.Ioi 0 =
                Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) :=
              Set.inter_eq_left.mpr fun r hr => lt_trans (by positivity) hr.1
            rw [intervalIntegral.integral_of_le hle, integral_indicator measurableSet_Ioc,
              Measure.restrict_restrict measurableSet_Ioc, hinter]
          simp_rw [hrew]
          refine tendsto_integral_of_dominated_convergence (fun r => ‖F' φ r‖)
            (fun n => hInt_F'.aestronglyMeasurable.indicator measurableSet_Ioc)
            hInt_F'.norm
            (fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => by
              by_cases h : r ∈ Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2)
              · rw [Set.indicator_of_mem h]
              · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg (F' φ r))
            (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
          have hr0 : 0 < r := hr
          obtain ⟨N, hN⟩ := exists_nat_gt (max r r⁻¹)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hNle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have hr_lt : r < (n : ℝ) + 2 := lt_of_le_of_lt (le_max_left r r⁻¹) (by linarith)
          have hinv_lt : ((n : ℝ) + 2)⁻¹ < r := by
            rw [inv_lt_comm₀ (by positivity) hr0]
            exact lt_of_le_of_lt (le_max_right r r⁻¹) (by linarith)
          have hmem : r ∈ Set.Ioc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) := ⟨hinv_lt, hr_lt.le⟩
          rw [Set.indicator_of_mem hmem]
        have htend_rhs : Tendsto (fun n : ℕ => ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), F' φ r)
            atTop (nhds 0) := by
          have hftc : ∀ n : ℕ, ∫ r in (((n : ℝ) + 2)⁻¹)..((n : ℝ) + 2), F' φ r =
              G₀ ((n : ℝ) + 2) - G₀ (((n : ℝ) + 2)⁻¹) := by
            intro n
            have hle : ((n : ℝ) + 2)⁻¹ ≤ (n : ℝ) + 2 := by
              have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              linarith [inv_le_one_of_one_le₀ h1]
            have hsub : Set.uIcc (((n : ℝ) + 2)⁻¹) ((n : ℝ) + 2) ⊆ Set.Ioi 0 := by
              rw [Set.uIcc_of_le hle]
              intro r hr; exact lt_of_lt_of_le (by positivity) hr.1
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun r hr => hG₀_deriv r (hsub hr))
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
                (hInt_F'.mono_set (Set.Ioc_subset_Icc_self.trans (by
                  rw [← Set.uIcc_of_le hle]; exact hsub))))
          simp_rw [hftc]
          have ht1 : Tendsto (fun n : ℕ => G₀ ((n : ℝ) + 2)) atTop (nhds 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have htop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              ((tendsto_rpow_mul_exp_neg_mul_atTop_8B s (u * cψ) hs0.le (mul_pos hu hcψ_pos)).comp htop)
              (fun n => norm_nonneg (G₀ ((n : ℝ) + 2)))
              (fun n => hG₀_norm ((n : ℝ) + 2) (by positivity))
          have ht2 : Tendsto (fun n : ℕ => G₀ (((n : ℝ) + 2)⁻¹)) atTop (nhds 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
              (fun n => norm_nonneg (G₀ (((n : ℝ) + 2)⁻¹))) (fun n => ?_)
            have hr0 : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
            have hr1 : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            have h1 := hG₀_norm (((n : ℝ) + 2)⁻¹) hr0
            have hexp1 : Real.exp (-(u * cψ) * ((n : ℝ) + 2)⁻¹) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hu hcψ_pos])
            have hpow1 : (((n : ℝ) + 2)⁻¹) ^ s ≤ ((n : ℝ) + 2)⁻¹ := by
              conv_rhs => rw [← Real.rpow_one (((n : ℝ) + 2)⁻¹)]
              exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hs
            have h2 : (((n : ℝ) + 2)⁻¹) ^ s * Real.exp (-(u * cψ) * ((n : ℝ) + 2)⁻¹) ≤
                ((n : ℝ) + 2)⁻¹ := by
              calc
                (((n : ℝ) + 2)⁻¹) ^ s * Real.exp (-(u * cψ) * ((n : ℝ) + 2)⁻¹)
                    ≤ (((n : ℝ) + 2)⁻¹) ^ s * 1 :=
                      mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg hr0.le s)
                _ = (((n : ℝ) + 2)⁻¹) ^ s := mul_one _
                _ ≤ ((n : ℝ) + 2)⁻¹ := hpow1
            exact le_trans h1 h2
          simpa using ht1.sub ht2
        exact tendsto_nhds_unique htend_lhs htend_rhs
      rw [← hzero_int]
      exact hparam.2
    exact complex_eq_of_continuousOn_Icc_hasDerivAt_zero_8B hψ_pos hJ_cont hJ_deriv
  have hJψ_val : Complex.exp (Complex.I * ((s * ψ : ℝ) : ℂ)) *
      ∫ r in Set.Ioi (0 : ℝ),
        Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)))) *
          ((r ^ (s - 1) : ℝ) : ℂ) =
      ((Real.Gamma s * u ^ (-s) : ℝ) : ℂ) := by
    rw [← hJ0, ← hJψ_eq]
    dsimp [J, F]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  have hmul := congrArg (fun z : ℂ => Complex.exp (-Complex.I * ((s * ψ : ℝ) : ℂ)) * z) hJψ_val
  rw [← mul_assoc, ← Complex.exp_add,
    show -Complex.I * ((s * ψ : ℝ) : ℂ) + Complex.I * ((s * ψ : ℝ) : ℂ) = 0 by ring,
    Complex.exp_zero, one_mul] at hmul
  exact hmul.trans (mul_comm _ _)

/-- Truncated exponential Taylor remainder `exp z - ∑_{m=0}^M z^m / m!`. -/
private noncomputable def expTaylorRem (M : ℕ) (z : ℂ) : ℂ :=
  Complex.exp z - ∑ m ∈ Finset.range (M + 1), z ^ m / (m.factorial : ℂ)

private lemma hasDerivAt_sum_pow_div_factorial_succ (w : ℂ) (t : ℝ) :
    ∀ N : ℕ,
      HasDerivAt
        (fun x : ℝ => ∑ k ∈ Finset.range N, ((x : ℂ) * w) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ))
        (∑ k ∈ Finset.range N, w * (((t : ℂ) * w) ^ k / (k.factorial : ℂ))) t
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const t (0 : ℂ)
  | N + 1 => by
    have ih := hasDerivAt_sum_pow_div_factorial_succ w t N
    have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t :=
      ((hasDerivAt_ofReal_comp_8B (hasDerivAt_id t)).mul_const w).congr_deriv (by simp)
    have hterm : HasDerivAt
        (fun x : ℝ => ((x : ℂ) * w) ^ (N + 1) / (((N + 1).factorial : ℕ) : ℂ))
        (w * (((t : ℂ) * w) ^ N / (N.factorial : ℂ))) t := by
      have hpow := (hlin.pow (N + 1)).div_const (((N + 1).factorial : ℕ) : ℂ)
      refine hpow.congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have hNf : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      field_simp
    have hsum := ih.add hterm
    change HasDerivAt
      (fun x : ℝ => (∑ k ∈ Finset.range N, ((x : ℂ) * w) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ)) +
        ((x : ℂ) * w) ^ (N + 1) / (((N + 1).factorial : ℕ) : ℂ)) _ t at hsum
    simpa only [Finset.sum_range_succ] using hsum

/-- Exact left-half-plane exponential Taylor remainder bound:
for `w ∈ ℂ` with `w.re ≤ 0` and any `M : ℕ`,
`‖exp w - ∑_{m=0}^M w^m / m!‖ ≤ ‖w‖^(M+1) / (M+1)!`. -/
private lemma norm_expTaylorRem_le (M : ℕ) :
    ∀ w : ℂ, w.re ≤ 0 → ‖expTaylorRem M w‖ ≤ ‖w‖ ^ (M + 1) / (((M + 1).factorial : ℕ) : ℝ) := by
  induction M with
  | zero =>
    intro w hw
    let g : ℝ → ℂ := fun t => expTaylorRem 0 ((t : ℂ) * w)
    have hg0 : g 0 = 0 := by
      dsimp [g, expTaylorRem]
      simp
    have hg1 : g 1 = expTaylorRem 0 w := by
      dsimp [g, expTaylorRem]
      simp
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (w * Complex.exp ((t : ℂ) * w)) t := by
      intro t
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t :=
        ((hasDerivAt_ofReal_comp_8B (hasDerivAt_id t)).mul_const w).congr_deriv (by simp)
      have hexp := hasDerivAt_cexp_comp_real_8B hlin
      have hsub := hexp.sub (hasDerivAt_const t (1 : ℂ))
      have hfun : g = fun x : ℝ => Complex.exp ((x : ℂ) * w) - 1 := by
        funext x; dsimp [g, expTaylorRem]; simp
      rw [hfun]
      exact hsub.congr_deriv (by ring)
    have hcont : Continuous (fun t : ℝ => w * Complex.exp ((t : ℂ) * w)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hftc : expTaylorRem 0 w = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) := by
      rw [← hg1, ← sub_zero (g 1), ← hg0]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t)
        (hcont.intervalIntegrable 0 1)).symm
    rw [hftc]
    have h1 : ‖∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w)‖ ≤
        ∫ t in (0 : ℝ)..1, ‖w * Complex.exp ((t : ℂ) * w)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have h2 : ∫ t in (0 : ℝ)..1, ‖w * Complex.exp ((t : ℂ) * w)‖ ≤ ∫ _ in (0 : ℝ)..1, ‖w‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont.norm.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) fun t ht => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : ((t : ℂ) * w).re = t * w.re := by simp [Complex.mul_re]
      rw [hre]
      have hexp1 : Real.exp (t * w.re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 hw)
      have hmul := mul_le_mul_of_nonneg_left hexp1 (norm_nonneg w)
      simpa using hmul
    have h3 : ∫ _ in (0 : ℝ)..1, ‖w‖ = ‖w‖ ^ 1 / (((1 : ℕ).factorial : ℕ) : ℝ) := by
      simp
    exact le_trans h1 (le_trans h2 h3.le)
  | succ M ih =>
    intro w hw
    let g : ℝ → ℂ := fun t => expTaylorRem (M + 1) ((t : ℂ) * w)
    have hg0 : g 0 = 0 := by
      dsimp [g, expTaylorRem]
      rw [zero_mul, Complex.exp_zero, Finset.sum_range_succ']
      simp
    have hg1 : g 1 = expTaylorRem (M + 1) w := by
      dsimp [g, expTaylorRem]
      simp
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (w * expTaylorRem M ((t : ℂ) * w)) t := by
      intro t
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t :=
        ((hasDerivAt_ofReal_comp_8B (hasDerivAt_id t)).mul_const w).congr_deriv (by simp)
      have hexp := hasDerivAt_cexp_comp_real_8B hlin
      have hsum := (hasDerivAt_const t (1 : ℂ)).add
        (hasDerivAt_sum_pow_div_factorial_succ w t (M + 1))
      have hfun : g = fun x : ℝ => Complex.exp ((x : ℂ) * w) -
          (1 + ∑ k ∈ Finset.range (M + 1),
            ((x : ℂ) * w) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℂ)) := by
        funext x
        dsimp [g, expTaylorRem]
        rw [Finset.sum_range_succ']
        simp [add_comm]
      rw [hfun]
      refine (hexp.sub hsum).congr_deriv ?_
      dsimp [expTaylorRem]
      rw [← Finset.mul_sum]
      ring
    have hcont : Continuous (fun t : ℝ => w * expTaylorRem M ((t : ℂ) * w)) := by
      dsimp [expTaylorRem]
      refine continuous_const.mul ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub ?_)
      exact continuous_finsetSum _ fun m _ =>
        ((Complex.continuous_ofReal.mul continuous_const).pow m).div_const _
    have hftc : expTaylorRem (M + 1) w = ∫ t in (0 : ℝ)..1, w * expTaylorRem M ((t : ℂ) * w) := by
      rw [← hg1, ← sub_zero (g 1), ← hg0]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t)
        (hcont.intervalIntegrable 0 1)).symm
    rw [hftc]
    have h1 : ‖∫ t in (0 : ℝ)..1, w * expTaylorRem M ((t : ℂ) * w)‖ ≤
        ∫ t in (0 : ℝ)..1, ‖w * expTaylorRem M ((t : ℂ) * w)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    let coeff : ℝ := ‖w‖ ^ (M + 2) / (((M + 1).factorial : ℕ) : ℝ)
    have h2 : ∫ t in (0 : ℝ)..1, ‖w * expTaylorRem M ((t : ℂ) * w)‖ ≤
        ∫ t in (0 : ℝ)..1, coeff * t ^ (M + 1) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont.norm.intervalIntegrable 0 1)
        ((continuous_const.mul (continuous_pow (M + 1))).intervalIntegrable 0 1) fun t ht => ?_
      rw [norm_mul]
      have htw_re : ((t : ℂ) * w).re ≤ 0 := by
        simp [Complex.mul_re]
        exact mul_nonpos_of_nonneg_of_nonpos ht.1 hw
      have hih := ih ((t : ℂ) * w) htw_re
      have htw_norm : ‖(t : ℂ) * w‖ = t * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [htw_norm, mul_pow] at hih
      have hmul := mul_le_mul_of_nonneg_left hih (norm_nonneg w)
      refine le_trans hmul ?_
      dsimp [coeff]
      rw [pow_succ']
      ring_nf
      exact le_rfl
    have h3 : ∫ t in (0 : ℝ)..1, coeff * t ^ (M + 1) =
        ‖w‖ ^ (M + 2) / (((M + 2).factorial : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [one_pow, zero_pow (Nat.succ_ne_zero (M + 1)), sub_zero]
      dsimp [coeff]
      rw [Nat.factorial_succ (M + 1), Nat.cast_mul]
      have hM2 : ((M + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (M + 1))
      have hMf : (((M + 1).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M + 1))
      push_cast
      field_simp
    exact le_trans h1 (le_trans h2 h3.le)

theorem stableSubordinator_density_gevrey_truncation_proof
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ (M : ℕ) (u : ℝ), 0 < u →
      |p u - ∑ m ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma (-((m : ℝ) * (α / 2))))) *
          u ^ (-(1 + (m : ℝ) * (α / 2)))| ≤
        C * B ^ (M + 1) *
          (Real.Gamma (1 + ((M + 1 : ℕ) : ℝ) * (α / 2)) / (((M + 1).factorial : ℝ))) *
          u ^ (-(1 + ((M + 1 : ℕ) : ℝ) * (α / 2))) := by
  dsimp only
  have hα0 : 0 < α := lt_trans zero_lt_one hα1
  let σ : ℝ := α / 2
  have hσ_gt : (1 / 2 : ℝ) < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < 1 := by dsimp [σ]; linarith
  have hσ0 : 0 < σ := by linarith
  -- Choose fixed rotation angle `θ₀ = π * (2 - α) / (4 * α) ∈ (0, π / 2)`
  let θ₀ : ℝ := Real.pi * (2 - α) / (4 * α)
  have hθ₀_pos : 0 < θ₀ := by
    dsimp [θ₀]
    have h2α : 0 < 2 - α := by linarith
    positivity
  have hθ₀_lt_pi2 : θ₀ < Real.pi / 2 := by
    dsimp [θ₀]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  let φ₀ : ℝ := (θ₀ + Real.pi / 2) * σ
  have hφ₀_eq : φ₀ = Real.pi * (1 + σ) / 4 := by
    dsimp [φ₀, θ₀, σ]
    field_simp
    ring
  have hφ₀_pos : 0 < φ₀ := by rw [hφ₀_eq]; positivity
  have hφ₀_lt : φ₀ < Real.pi / 2 := by
    rw [hφ₀_eq]
    nlinarith [Real.pi_pos]
  have hcos_φ₀ : 0 < Real.cos φ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₀_lt⟩
  let ψ₀ : ℝ := Real.pi / 2 - θ₀
  have hψ₀_pos : 0 < ψ₀ := sub_pos.mpr hθ₀_lt_pi2
  have hψ₀_lt : ψ₀ < Real.pi / 2 := by dsimp [ψ₀]; linarith
  let c₀ : ℝ := Real.sin θ₀
  have hc₀_pos : 0 < c₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hcos_ψ₀ : Real.cos ψ₀ = c₀ := by
    dsimp [ψ₀, c₀]
    exact Real.cos_pi_div_two_sub θ₀
  -- Constants `C = (π * c₀)⁻¹` and `B = c₀ ^ (-σ)`
  let C : ℝ := (Real.pi * c₀)⁻¹
  let B : ℝ := c₀ ^ (-σ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hc₀_pos (-σ)
  refine ⟨C, B, hC_pos, hB_pos, fun M u hu => ?_⟩
  -- Apply 7C ray rotation at `θ = θ₀`
  have hrot := (stableSubordinator_fourier_density_and_ray_rotation α hα0 hα2 μ hμ).2.2.2
    u θ₀ hu hθ₀_pos.le hθ₀_lt_pi2.le hφ₀_lt
  let w : ℝ → ℂ := fun r => -((r ^ σ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ))
  let H : ℝ → ℂ := fun r =>
    Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ₀ : ℂ)))) *
      Complex.exp (w r) * Complex.exp (-Complex.I * (θ₀ : ℂ))
  have he_ψ₀ : Complex.exp (Complex.I * (ψ₀ : ℂ)) = Complex.I * Complex.exp (-Complex.I * (θ₀ : ℂ)) := by
    have hsplit : Complex.I * (ψ₀ : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + (-Complex.I * (θ₀ : ℂ)) := by
      dsimp [ψ₀]; push_cast; ring
    rw [hsplit, Complex.exp_add, cexp_mul_I_real_8B (Real.pi / 2), Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hrot_H :
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))) =
      ∫ r in Set.Ioi (0 : ℝ), H r := by
    rw [hrot]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    dsimp [H, w, φ₀, σ]
    rw [he_ψ₀]
    simp only [← Complex.exp_add]
    congr 1
    ring
  have hw_re : ∀ r ∈ Set.Ioi (0 : ℝ), (w r).re ≤ 0 := by
    intro r hr
    have hr0 : 0 < r := hr
    dsimp [w]
    rw [cexp_neg_I_mul_real_8B]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one]
    have h1 : 0 ≤ r ^ σ * Real.cos φ₀ := mul_nonneg (Real.rpow_nonneg hr0.le σ) hcos_φ₀.le
    linarith
  have hw_norm : ∀ r ∈ Set.Ioi (0 : ℝ), ‖w r‖ = r ^ σ := by
    intro r hr
    have hr0 : 0 < r := hr
    dsimp [w]
    have he1 : ‖Complex.exp (-Complex.I * (φ₀ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hr0.le σ), he1, mul_one]
  -- Integrability of `H` on `(0, ∞)`
  have hH_int : IntegrableOn H (Set.Ioi 0) volume := by
    have hdom := (integral_exp_neg_mul_rpow_8B 1 (u * c₀) one_pos (mul_pos hu hc₀_pos)).1
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
    · dsimp [H, w]
      refine (((Complex.continuous_exp.measurable.comp
        ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const).neg).mul
        (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const σ)).neg.mul
            measurable_const))).mul measurable_const).aestronglyMeasurable
    · have hr0 : 0 < r := hr
      dsimp [H]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ₀ : ℂ)))).re = -u * r * c₀ := by
        rw [cexp_mul_I_real_8B, hcos_ψ₀]
        simp [Complex.mul_re]
      have hre3 : (-Complex.I * (θ₀ : ℂ)).re = 0 := by simp [Complex.mul_re]
      rw [hre1, hre3, Real.exp_zero, mul_one, sub_self, Real.rpow_zero, mul_one]
      have hexp2 : Real.exp (w r).re ≤ 1 := Real.exp_le_one_iff.mpr (hw_re r hr)
      have hmul := mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos (-u * r * c₀)).le
      have harg : -(u * r * c₀) = -(u * c₀ * r) := by ring
      simpa [harg] using hmul
  -- Define the `m`-th Taylor term integrand on the rotated ray
  let term : ℕ → ℝ → ℂ := fun m r =>
    Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ₀ : ℂ)))) *
      (w r ^ m / (m.factorial : ℂ)) * Complex.exp (-Complex.I * (θ₀ : ℂ))
  have hterm_prop : ∀ m : ℕ,
      IntegrableOn (term m) (Set.Ioi 0) volume ∧
      ∫ r in Set.Ioi (0 : ℝ), term m r =
        ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
          ((Real.Gamma (1 + (m : ℝ) * σ) * u ^ (-(1 + (m : ℝ) * σ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 2 + Real.pi * ((m : ℝ) * σ) : ℝ) : ℂ)) := by
    intro m
    let sm : ℝ := 1 + (m : ℝ) * σ
    have hsm1 : 1 ≤ sm := by dsimp [sm]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hbase := rotated_gamma_integral_8B sm u ψ₀ hsm1 hu hψ₀_pos.le hψ₀_lt
    let cm : ℂ := ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
      Complex.exp (-Complex.I * (((m : ℝ) * φ₀ : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (θ₀ : ℂ))
    have hrew : ∀ r ∈ Set.Ioi (0 : ℝ),
        term m r = cm *
          (Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ₀ : ℂ)))) *
            ((r ^ (sm - 1) : ℝ) : ℂ)) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hwm : w r ^ m = (-1 : ℂ) ^ m * ((r ^ (sm - 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((m : ℝ) * φ₀ : ℝ) : ℂ)) := by
        dsimp [w]
        rw [show -((r ^ σ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ)) =
              (-1 : ℂ) * ((r ^ σ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ₀ : ℂ)) by ring,
          mul_pow, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast (r ^ σ) m,
          ← Real.rpow_mul hr0.le, mul_comm σ (m : ℝ),
          show (m : ℝ) * σ = sm - 1 by dsimp [sm]; ring,
          ← Complex.exp_nat_mul,
          show (m : ℂ) * (-Complex.I * (φ₀ : ℂ)) = -Complex.I * (((m : ℝ) * φ₀ : ℝ) : ℂ) by
            simp only [Complex.ofReal_mul, Complex.ofReal_natCast]; ring]
      dsimp [term, cm]
      rw [hwm]
      ring
    refine ⟨(hbase.1.const_mul cm).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => (hrew r hr).symm), ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, hbase.2]
    dsimp [cm, sm]
    have hphase :
        Complex.exp (-Complex.I * (((m : ℝ) * φ₀ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (θ₀ : ℂ)) *
          Complex.exp (-Complex.I * (((1 + (m : ℝ) * σ) * ψ₀ : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((Real.pi / 2 + Real.pi * ((m : ℝ) * σ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hreal : (m : ℝ) * φ₀ + θ₀ + (1 + (m : ℝ) * σ) * ψ₀ =
          Real.pi / 2 + Real.pi * ((m : ℝ) * σ) := by
        dsimp [φ₀, ψ₀]
        ring
      have hcast : (((m : ℝ) * φ₀ : ℝ) : ℂ) + (θ₀ : ℂ) + (((1 + (m : ℝ) * σ) * ψ₀ : ℝ) : ℂ) =
          ((Real.pi / 2 + Real.pi * ((m : ℝ) * σ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_add, ← Complex.ofReal_add, hreal]
      linear_combination -Complex.I * hcast
    calc
      ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
          Complex.exp (-Complex.I * (((m : ℝ) * φ₀ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (θ₀ : ℂ)) *
          (((Real.Gamma (1 + (m : ℝ) * σ) * u ^ (-(1 + (m : ℝ) * σ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((1 + (m : ℝ) * σ) * ψ₀ : ℝ) : ℂ)))
          = ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
              ((Real.Gamma (1 + (m : ℝ) * σ) * u ^ (-(1 + (m : ℝ) * σ)) : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (((m : ℝ) * φ₀ : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (θ₀ : ℂ)) *
                Complex.exp (-Complex.I * (((1 + (m : ℝ) * σ) * ψ₀ : ℝ) : ℂ))) := by ring
      _ = ((-1 : ℂ) ^ m / (m.factorial : ℂ)) *
            ((Real.Gamma (1 + (m : ℝ) * σ) * u ^ (-(1 + (m : ℝ) * σ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi / 2 + Real.pi * ((m : ℝ) * σ) : ℝ) : ℂ)) := by
              rw [hphase]
  have hterm_re_zero : (1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), term 0 r).re = 0 := by
    rw [(hterm_prop 0).2]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero, zero_mul,
      add_zero, one_mul, cexp_neg_I_mul_real_8B]
    simp [Complex.mul_re]
  have hterm_re_succ : ∀ m : ℕ,
      (1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), term (m + 1) r).re =
        ((-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
          Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))) *
          u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := by
    intro m
    rw [(hterm_prop (m + 1)).2]
    have hpre : ((-1 : ℂ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℂ)) *
        ((Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
          u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) : ℝ) : ℂ) =
        ((((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
            u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hpre, cexp_neg_I_mul_real_8B]
    have hcos_shift : Real.cos (Real.pi / 2 + Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) =
        -Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, hcos_shift]
    have href := gamma_reflection_neg_inv_8B (((m + 1 : ℕ) : ℝ) * σ)
      (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hσ0)
    have hcomb : (1 / Real.pi) * (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
        (-Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)))) =
        (-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
          Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ))) := by
      have h1 : (1 / Real.pi) * (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
          (-Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)))) =
          -((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
              Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ)) / Real.pi) := by ring
      rw [h1, href]
      ring
    calc
      (1 / Real.pi) * (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          (Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) * u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ))) *
          (-Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ))))
          = ((1 / Real.pi) * (((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
              Real.Gamma (1 + ((m + 1 : ℕ) : ℝ) * σ) *
              (-Real.sin (Real.pi * (((m + 1 : ℕ) : ℝ) * σ))))) *
            u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := by ring
      _ = ((-1 : ℝ) ^ (m + 1) / (((m + 1).factorial : ℝ) *
            Real.Gamma (-(((m + 1 : ℕ) : ℝ) * σ)))) *
          u ^ (-(1 + ((m + 1 : ℕ) : ℝ) * σ)) := by rw [hcomb]
  -- Express the truncated remainder as a single integral over `(0, ∞)`
  have hsum_int : IntegrableOn (fun r : ℝ => ∑ m ∈ Finset.range (M + 1), term m r)
      (Set.Ioi 0) volume :=
    integrable_finsetSum _ fun m _ => (hterm_prop m).1
  have hrem_int : IntegrableOn (fun r : ℝ => H r - ∑ m ∈ Finset.range (M + 1), term m r)
      (Set.Ioi 0) volume :=
    hH_int.sub hsum_int
  have hdiff_eq :
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re -
        ∑ m ∈ Finset.Icc 1 M,
          ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma (-((m : ℝ) * (α / 2))))) *
            u ^ (-(1 + (m : ℝ) * (α / 2))) =
      (1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), (H r - ∑ m ∈ Finset.range (M + 1), term m r)).re := by
    rw [hrot_H, integral_sub hH_int hsum_int, Complex.sub_re, mul_sub]
    congr 1
    rw [integral_finsetSum _ fun m _ => (hterm_prop m).1, Finset.sum_range_succ',
      Complex.add_re, mul_add, Complex.re_sum, Finset.mul_sum, hterm_re_zero, add_zero,
      sum_Icc_one_eq_sum_range_succ_8B]
    refine Finset.sum_congr rfl fun m _ => (hterm_re_succ m).symm
  rw [hdiff_eq]
  -- Bound the remainder integral using `norm_expTaylorRem_le` and `integral_exp_neg_mul_rpow_8B`
  let sM : ℝ := 1 + ((M + 1 : ℕ) : ℝ) * σ
  have hsM_pos : 0 < sM := by dsimp [sM]; positivity
  have hdom_M := integral_exp_neg_mul_rpow_8B sM (u * c₀) hsM_pos (mul_pos hu hc₀_pos)
  have hpt_bound : ∀ r ∈ Set.Ioi (0 : ℝ),
      ‖H r - ∑ m ∈ Finset.range (M + 1), term m r‖ ≤
        (((M + 1).factorial : ℝ))⁻¹ * (Real.exp (-(u * c₀) * r) * r ^ (sM - 1)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hfac : H r - ∑ m ∈ Finset.range (M + 1), term m r =
        Complex.exp (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ₀ : ℂ)))) *
          expTaylorRem M (w r) * Complex.exp (-Complex.I * (θ₀ : ℂ)) := by
      dsimp [H, term, expTaylorRem]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-((u : ℂ) * (r : ℂ) * Complex.exp (Complex.I * (ψ₀ : ℂ)))).re = -(u * c₀) * r := by
      rw [cexp_mul_I_real_8B, hcos_ψ₀]
      simp [Complex.mul_re]
      ring
    have hre3 : (-Complex.I * (θ₀ : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre1, hre3, Real.exp_zero, mul_one]
    have hrem_le := norm_expTaylorRem_le M (w r) (hw_re r hr)
    rw [hw_norm r hr] at hrem_le
    have hrpow_eq : (r ^ σ) ^ (M + 1) = r ^ (sM - 1) := by
      rw [← Real.rpow_natCast (r ^ σ) (M + 1), ← Real.rpow_mul hr0.le]
      congr 1
      dsimp [sM]
      ring
    rw [hrpow_eq] at hrem_le
    have hmul := mul_le_mul_of_nonneg_left hrem_le (Real.exp_pos (-(u * c₀) * r)).le
    calc
      Real.exp (-(u * c₀) * r) * ‖expTaylorRem M (w r)‖
          ≤ Real.exp (-(u * c₀) * r) * (r ^ (sM - 1) / ((M + 1).factorial : ℝ)) := hmul
      _ = (((M + 1).factorial : ℝ))⁻¹ * (Real.exp (-(u * c₀) * r) * r ^ (sM - 1)) := by
            rw [div_eq_mul_inv]; ring
  have hint_le :
      ∫ r in Set.Ioi (0 : ℝ), ‖H r - ∑ m ∈ Finset.range (M + 1), term m r‖ ≤
      (((M + 1).factorial : ℝ))⁻¹ * (Real.Gamma sM * (u * c₀) ^ (-sM)) := by
    have h1 := integral_mono_ae hrem_int.norm (hdom_M.1.const_mul (((M + 1).factorial : ℝ))⁻¹)
      (ae_restrict_of_forall_mem measurableSet_Ioi hpt_bound)
    rwa [integral_const_mul, hdom_M.2] at h1
  have habs_le :
      |(1 / Real.pi) * (∫ r in Set.Ioi (0 : ℝ), (H r - ∑ m ∈ Finset.range (M + 1), term m r)).re| ≤
      (1 / Real.pi) * ((((M + 1).factorial : ℝ))⁻¹ * (Real.Gamma sM * (u * c₀) ^ (-sM))) := by
    rw [abs_mul, abs_of_pos (div_pos one_pos Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos one_pos Real.pi_pos).le
    exact le_trans (Complex.abs_re_le_norm _)
      (le_trans (norm_integral_le_integral_norm _) hint_le)
  refine le_trans habs_le ?_
  have huc₀ : (u * c₀) ^ (-sM) = c₀⁻¹ * B ^ (M + 1) * u ^ (-sM) := by
    rw [Real.mul_rpow hu.le hc₀_pos.le]
    have hc₀_pow : c₀ ^ (-sM) = c₀⁻¹ * B ^ (M + 1) := by
      dsimp [sM, B]
      rw [show -(1 + ((M + 1 : ℕ) : ℝ) * σ) = (-1 : ℝ) + (-σ) * ((M + 1 : ℕ) : ℝ) by ring,
        Real.rpow_add hc₀_pos, Real.rpow_neg_one, Real.rpow_mul hc₀_pos.le, Real.rpow_natCast]
    rw [hc₀_pow]
    ring
  rw [huc₀]
  dsimp [C, sM, σ]
  rw [mul_inv, one_div, div_eq_mul_inv (Real.Gamma _)]
  ring_nf
  exact le_rfl

end FractionalTorusHeatTrace

open MeasureTheory

theorem solution
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : FractionalTorusHeatTrace.IsStableSubordinatorMeasure α μ) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ (M : ℕ) (u : ℝ), 0 < u →
      |p u - ∑ m ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma (-((m : ℝ) * (α / 2))))) *
          u ^ (-(1 + (m : ℝ) * (α / 2)))| ≤
        C * B ^ (M + 1) *
          (Real.Gamma (1 + ((M + 1 : ℕ) : ℝ) * (α / 2)) / (((M + 1).factorial : ℝ))) *
          u ^ (-(1 + ((M + 1 : ℕ) : ℝ) * (α / 2))) := by
  exact FractionalTorusHeatTrace.stableSubordinator_density_gevrey_truncation_proof α hα1 hα2 μ hμ