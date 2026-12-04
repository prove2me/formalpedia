-- Prove2me | solution 1 for FractionalTorusHeatTrace.epstein_zeta_critical_regime_alpha_one
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T11:27:44.21522+00:00
-- url     : https://prove2.me/submissions/95caf5da-737c-44bc-9185-9c39761f354f

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_6b.hex_58.Thm_FractionalTorusHeatTrace_epsteinZeta_summable_and_bound
import Theorems.hex_f5.hex_1c.Thm_FractionalTorusHeatTrace_shortestNonzeroLength_pos_and_le
import Theorems.hex_45.hex_60.Thm_FractionalTorusHeatTrace_classicalThetaTrace_poisson_identity
import Theorems.hex_de.hex_b3.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_subordination
import Theorems.hex_bd.hex_bd.Thm_FractionalTorusHeatTrace_scale_split_dual_trace_identity
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Any full-rank `ℤ`-lattice in `ℝ^d` is countable. -/
private lemma countable_of_isZLattice_7B {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology L] [IsZLattice ℝ L] : Countable L := by
  haveI : Module.Free ℤ L := ZLattice.module_free ℝ L
  haveI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  exact (Module.Free.chooseBasis ℤ L).equivFun.toEquiv.countable_iff.mpr inferInstance

/-- Integrability of `x ↦ exp (-x) * x^(s - 1)` on `(0, ∞)` for `s > 0`. -/
private lemma integrableOn_gamma_integrand (s : ℝ) (hs : 0 < s) :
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
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hx0.le (s - 1)]
  have hint_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (s + 1)
    have hdom : IntegrableOn (fun x : ℝ => (N.factorial : ℝ) * x ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul (N.factorial : ℝ)
    refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx1 : 1 ≤ x := le_of_lt hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]
    have hexp_ge : x ^ N / (N.factorial : ℝ) ≤ Real.exp x := by
      have hsum := Real.sum_le_exp_of_nonneg hx0.le (N + 1)
      have hterm := Finset.single_le_sum
        (f := fun i => x ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg hx0.le i) (Nat.cast_nonneg _))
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
            mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hx0.le _)
      _ = (N.factorial : ℝ) * (x ^ (s - 1) / x ^ (N : ℝ)) := by
            rw [Real.rpow_natCast]; ring
      _ = (N.factorial : ℝ) * x ^ (s - 1 - (N : ℝ)) := by
            rw [← Real.rpow_sub hx0]
      _ ≤ (N.factorial : ℝ) * x ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
              (Nat.cast_nonneg _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hint_Ioc.union hint_Ioi

private lemma lintegral_gamma_integrand (s : ℝ) (hs : 0 < s) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * x ^ (s - 1)) =
      ENNReal.ofReal (Real.Gamma s) := by
  rw [Real.Gamma_eq_integral hs]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_gamma_integrand s hs)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))).symm

/-- Scaled Gamma integral: for `s > 0` and `c > 0`, `x ↦ exp (-c * x) * x^(s - 1)` is
integrable on `(0, ∞)` with integral `Γ(s) * c^(-s)`. -/
private lemma integrableOn_and_integral_exp_neg_mul_rpow (s c : ℝ) (hs : 0 < s) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) volume ∧
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) = Real.Gamma s * c ^ (-s) := by
  have himg : (fun x : ℝ => c * x) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact mul_pos hc hx
    · intro hy; exact ⟨y / c, div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩
  have hf' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => c * u) c (Set.Ioi 0) x :=
    fun x _ => (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => c * x) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => mul_left_cancel₀ hc.ne' h
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun y : ℝ => ENNReal.ofReal (Real.exp (-y) * y ^ (s - 1)))
  rw [himg, lintegral_gamma_integrand s hs] at hjac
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
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),
      ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _), mul_comm (c ^ (-s))] at hmul
    exact hmul
  have hnonneg : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ Real.exp (-c * x) * x ^ (s - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x) * x ^ (s - 1)) (Set.Ioi 0) volume := by
    refine ⟨((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (measurable_id.pow_const (s - 1))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg, hlint]
    exact ENNReal.ofReal_lt_top
  have hval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) * x ^ (s - 1) = Real.Gamma s * c ^ (-s) := by
    have h := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [hlint] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnonneg)
      (mul_nonneg (Real.Gamma_pos_of_pos hs).le (Real.rpow_nonneg hc.le _))).mp h
  exact ⟨hint, hval⟩

/-- Half-line Gaussian `lintegral`: `∫⁻ x in (0, ∞), ofReal (exp (-x^2)) = ofReal (√π / 2)`. -/
private lemma lintegral_gaussian_Ioi :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
  have hfull : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi) := by
    have hg := integral_gaussian (1 : ℝ)
    have hint := integrable_exp_neg_mul_sq one_pos
    have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)
    rw [hg, div_one] at hof
    simpa [one_mul] using hof.symm
  have hneg : ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2))) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2))) := by
    have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      constructor
      · rintro ⟨x, hx, rfl⟩; linarith
      · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
    have hf' : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => -u) (-1) (Set.Ioi 0) x :=
      fun x _ => (hasDerivAt_id x).neg.hasDerivWithinAt
    have hinj : Set.InjOn (fun x : ℝ => -x) (Set.Ioi (0 : ℝ)) :=
      fun _ _ _ _ h => neg_inj.mp h
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
      (fun y : ℝ => ENNReal.ofReal (Real.exp (-(y ^ 2))))
    rw [himg] at hjac
    simpa using hjac
  have hsplit : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2))) =
      (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2)))) +
      (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2)))) := by
    have h1 := (lintegral_add_compl (μ := volume)
      (fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2)))) (measurableSet_Ioi (a := (0 : ℝ)))).symm
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    have hIic : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2))) =
        ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2))) := by
      rw [← Set.Iio_union_right (a := (0 : ℝ)),
        lintegral_union (measurableSet_singleton 0) (by simp)]
      simp
    rw [h1, hcompl, hIic, hneg]
  rw [hsplit, ← two_mul] at hfull
  have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (1 / 2 : ℝ) * z) hfull
  rw [← mul_assoc, show ENNReal.ofReal (1 / 2 : ℝ) * 2 = 1 by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num,
    one_mul, ← ENNReal.ofReal_mul (by norm_num)] at hmul
  convert hmul using 2
  ring

/-- Cauchy–Schlömilch identity: for `a > 0`,
`∫⁻ x in (0, ∞), ofReal (exp (-(x - a/x)^2)) = ofReal (√π / 2)`. -/
private lemma lintegral_cauchy_schlomilch (a : ℝ) (ha : 0 < a) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
  let J : ℝ≥0∞ := ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2)))
  -- Substitution `x = a / y` gives `J = ∫⁻ y in (0, ∞), ofReal (a / y^2 * exp (-(y - a/y)^2))`
  have hJ_inv : J = ∫⁻ y in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (a / y ^ 2) * ENNReal.ofReal (Real.exp (-((y - a / y) ^ 2))) := by
    have himg : (fun y : ℝ => a / y) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext x; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact div_pos ha hy
      · intro hx; exact ⟨a / x, div_pos ha hx, div_div_cancel₀ ha.ne'⟩
    have hf' : ∀ y ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun u : ℝ => a / u) (-(a / y ^ 2)) (Set.Ioi 0) y := by
      intro y hy
      have hy0 : 0 < y := hy
      have h1 : HasDerivWithinAt (fun u : ℝ => a / u) ((0 * y - a * 1) / y ^ 2) (Set.Ioi 0) y :=
        ((hasDerivAt_const y a).div (hasDerivAt_id y) hy0.ne').hasDerivWithinAt
      exact h1.congr_deriv (by ring)
    have hinj : Set.InjOn (fun y : ℝ => a / y) (Set.Ioi (0 : ℝ)) := by
      intro y₁ hy₁ y₂ hy₂ h
      have hy₁' : 0 < y₁ := hy₁
      have hy₂' : 0 < y₂ := hy₂
      have this := congrArg (fun z => z * y₁ * y₂) h
      dsimp at this
      field_simp at this
      exact this.symm
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
      (fun x : ℝ => ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2))))
    rw [himg] at hjac
    change ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2))) = _
    rw [hjac]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_)
    have hy0 : 0 < y := hy
    dsimp only
    rw [abs_neg, abs_of_pos (div_pos ha (pow_pos hy0 2)), div_div_cancel₀ ha.ne']
    congr 3
    ring
  -- Add the two expressions and substitute `w = x - a / x`
  have h2J : J + J = ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (1 + a / x ^ 2) * ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2))) := by
    have hadd :
        ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (1 + a / x ^ 2) * ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2))) =
        (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2)))) +
        (∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (a / x ^ 2) * ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2)))) := by
      have hrew : (fun x : ℝ =>
            ENNReal.ofReal (1 + a / x ^ 2) * ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2)))) =
          (fun x : ℝ =>
            ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2))) +
            ENNReal.ofReal (a / x ^ 2) * ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2)))) := by
        funext x
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul]
      rw [hrew, lintegral_add_left']
      exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_id.sub (measurable_const.div measurable_id)).pow_const 2).neg)).aemeasurable
    rw [hadd, ← hJ_inv]
  have himg3 : (fun x : ℝ => x - a / x) '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext w
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    let x : ℝ := (w + Real.sqrt (w ^ 2 + 4 * a)) / 2
    have hsq_pos : 0 < w ^ 2 + 4 * a := by nlinarith [sq_nonneg w]
    have hlt : |w| < Real.sqrt (w ^ 2 + 4 * a) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg w) (by linarith)
    have hx_pos : 0 < x := by
      dsimp [x]
      have hw : -w ≤ |w| := neg_le_abs w
      linarith
    refine ⟨x, hx_pos, ?_⟩
    have hquad : x ^ 2 - w * x = a := by
      dsimp [x]
      have hsq : (Real.sqrt (w ^ 2 + 4 * a)) ^ 2 = w ^ 2 + 4 * a := Real.sq_sqrt hsq_pos.le
      nlinarith
    have h1 : (x - w) * x = a := by linarith
    have h2 : x - w = a / x := eq_div_of_mul_eq hx_pos.ne' h1
    linarith
  have hf3' : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ => u - a / u) (1 + a / x ^ 2) (Set.Ioi 0) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have h2 : HasDerivWithinAt (fun u : ℝ => u - a / u) (1 - (0 * x - a * 1) / x ^ 2)
        (Set.Ioi 0) x :=
      ((hasDerivAt_id x).sub ((hasDerivAt_const x a).div (hasDerivAt_id x) hx0.ne')).hasDerivWithinAt
    exact h2.congr_deriv (by ring)
  have hinj3 : Set.InjOn (fun x : ℝ => x - a / x) (Set.Ioi (0 : ℝ)) := by
    intro x₁ hx₁ x₂ hx₂ h
    have hx₁' : 0 < x₁ := hx₁
    have hx₂' : 0 < x₂ := hx₂
    have hmul : (x₁ - x₂) * (x₁ * x₂ + a) = 0 := by
      have h1 := congrArg (fun z => z * (x₁ * x₂)) h
      dsimp at h1
      field_simp at h1
      linarith
    have hpos : 0 < x₁ * x₂ + a := by positivity
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · linarith
  have hjac3 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf3' hinj3
    (fun w : ℝ => ENNReal.ofReal (Real.exp (-(w ^ 2))))
  rw [himg3, Measure.restrict_univ] at hjac3
  have hfull : ∫⁻ w : ℝ, ENNReal.ofReal (Real.exp (-(w ^ 2))) =
      ENNReal.ofReal (Real.sqrt Real.pi) := by
    have hg := integral_gaussian (1 : ℝ)
    have hint := integrable_exp_neg_mul_sq one_pos
    have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)
    rw [hg, div_one] at hof
    simpa [one_mul] using hof.symm
  have hjac3' : ENNReal.ofReal (Real.sqrt Real.pi) = J + J := by
    rw [← hfull, hjac3, h2J]
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx0 : 0 < x := hx
    dsimp only
    rw [abs_of_pos (by positivity)]
  rw [← two_mul] at hjac3'
  have hmul := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (1 / 2 : ℝ) * z) hjac3'.symm
  rw [← mul_assoc, show ENNReal.ofReal (1 / 2 : ℝ) * 2 = 1 by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num,
    one_mul, ← ENNReal.ofReal_mul (by norm_num)] at hmul
  convert hmul using 2
  ring

/-- The explicit Lévy–Smirnov density `p_{1/2}(u) = (2 √π)⁻¹ u^(-3/2) exp (-1 / (4 u))`. -/
private noncomputable def levySmirnovDensity (u : ℝ) : ℝ :=
  (2 * Real.sqrt Real.pi)⁻¹ * u ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / (4 * u)))

/-- The Lévy–Smirnov probability measure on `(0, ∞)`. -/
private noncomputable def levySmirnovMeasure : Measure ℝ :=
  volume.withDensity (fun u => (Set.Ioi (0 : ℝ)).indicator
    (fun x => ENNReal.ofReal (levySmirnovDensity x)) u)

/-- Exact Laplace `lintegral` of `levySmirnovDensity`:
`∫⁻ u in (0, ∞), ofReal (exp (-λ u) * p_{1/2}(u)) = ofReal (exp (-λ^(1/2)))` for `λ ≥ 0`. -/
private lemma lintegral_levySmirnov_laplace (lam : ℝ) (hlam : 0 ≤ lam) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-lam * u) * levySmirnovDensity u) =
      ENNReal.ofReal (Real.exp (-lam ^ ((1 : ℝ) / 2))) := by
  have hπpos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have himg : (fun x : ℝ => (4 * x ^ 2)⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; positivity
    · intro hu
      refine ⟨(2 * Real.sqrt u)⁻¹, by positivity, ?_⟩
      rw [inv_pow, mul_pow, Real.sq_sqrt hu.le]
      field_simp [hu.ne']
      norm_num
  have hf' : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ => (4 * y ^ 2)⁻¹) (-(2 * x ^ 3)⁻¹) (Set.Ioi 0) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have h1 : HasDerivAt (fun y : ℝ => 4 * y ^ 2) (8 * x) x := by
      refine ((hasDerivAt_pow 2 x).const_mul 4).congr_deriv ?_
      simp [Nat.cast_ofNat]
      ring
    have h2 := h1.inv (by positivity : 4 * x ^ 2 ≠ 0)
    refine h2.hasDerivWithinAt.congr_deriv ?_
    field_simp
    ring
  have hinj : Set.InjOn (fun x : ℝ => (4 * x ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) := by
    intro x₁ hx₁ x₂ hx₂ h
    have hx₁' : 0 < x₁ := hx₁
    have hx₂' : 0 < x₂ := hx₂
    have hsq : x₁ ^ 2 = x₂ ^ 2 := by
      have h1 := inv_inj.mp h
      linarith
    nlinarith
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun u : ℝ => ENNReal.ofReal (Real.exp (-lam * u) * levySmirnovDensity u))
  rw [himg] at hjac
  rw [hjac]
  have hsimpl : ∀ x ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal |-(2 * x ^ 3)⁻¹| *
        ENNReal.ofReal (Real.exp (-lam * (4 * x ^ 2)⁻¹) * levySmirnovDensity (4 * x ^ 2)⁻¹) =
      ENNReal.ofReal (2 / Real.sqrt Real.pi) *
        ENNReal.ofReal (Real.exp (-lam / (4 * x ^ 2) - x ^ 2)) := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [abs_neg, abs_of_pos (by positivity : 0 < (2 * x ^ 3)⁻¹),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold levySmirnovDensity
    have hpow : ((4 * x ^ 2)⁻¹) ^ (-(3 : ℝ) / 2) = 8 * x ^ 3 := by
      rw [neg_div, Real.rpow_neg (by positivity), Real.inv_rpow (by positivity), inv_inv,
        show (4 * x ^ 2 : ℝ) = (2 * x) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
        ← Real.rpow_mul (by positivity), show (2 : ℝ) * (3 / 2) = 3 by norm_num,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hexp_eq : -(1 / (4 * (4 * x ^ 2)⁻¹)) = -(x ^ 2) := by
      field_simp
    rw [hpow, hexp_eq]
    have hprod_exp : Real.exp (-lam * (4 * x ^ 2)⁻¹) * Real.exp (-(x ^ 2)) =
        Real.exp (-lam / (4 * x ^ 2) - x ^ 2) := by
      rw [← Real.exp_add, show -lam * (4 * x ^ 2)⁻¹ + -(x ^ 2) = -lam / (4 * x ^ 2) - x ^ 2 by ring]
    calc
      (2 * x ^ 3)⁻¹ * (Real.exp (-lam * (4 * x ^ 2)⁻¹) *
          ((2 * Real.sqrt Real.pi)⁻¹ * (8 * x ^ 3) * Real.exp (-(x ^ 2))))
          = ((2 * x ^ 3)⁻¹ * (8 * x ^ 3) * (2 * Real.sqrt Real.pi)⁻¹) *
              (Real.exp (-lam * (4 * x ^ 2)⁻¹) * Real.exp (-(x ^ 2))) := by ring
      _ = (2 / Real.sqrt Real.pi) * Real.exp (-lam / (4 * x ^ 2) - x ^ 2) := by
            rw [hprod_exp]; field_simp; ring
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hsimpl),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [neg_zero, zero_div, zero_sub, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0),
      Real.exp_zero]
    rw [lintegral_gaussian_Ioi, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · let a : ℝ := Real.sqrt lam / 2
    have ha : 0 < a := by positivity
    have h2a : 2 * a = lam ^ ((1 : ℝ) / 2) := by
      dsimp [a]; rw [Real.sqrt_eq_rpow]; ring
    have ha2 : a ^ 2 = lam / 4 := by
      dsimp [a]; rw [div_pow, Real.sq_sqrt hlam_pos.le]; norm_num
    have hcomp : ∀ x ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-lam / (4 * x ^ 2) - x ^ 2)) =
        ENNReal.ofReal (Real.exp (-lam ^ ((1 : ℝ) / 2))) *
          ENNReal.ofReal (Real.exp (-((x - a / x) ^ 2))) := by
      intro x hx
      have hx0 : 0 < x := hx
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      rw [← h2a]
      have hsq : (x - a / x) ^ 2 = x ^ 2 - 2 * a + a ^ 2 / x ^ 2 := by
        field_simp; ring
      rw [hsq, ha2]
      field_simp
      ring
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hcomp),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_cauchy_schlomilch a ha,
      ← mul_assoc, mul_comm (ENNReal.ofReal (2 / Real.sqrt Real.pi)), mul_assoc,
      ← ENNReal.ofReal_mul (by positivity),
      show (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 by field_simp [hπpos.ne'],
      ENNReal.ofReal_one, mul_one]

/-- The explicit Lévy–Smirnov measure satisfies `IsStableSubordinatorMeasure 1`. -/
private lemma isStableSubordinatorMeasure_levySmirnov :
    IsStableSubordinatorMeasure 1 levySmirnovMeasure := by
  have hw_meas : Measurable (fun u : ℝ =>
      (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (levySmirnovDensity x)) u) := by
    refine Measurable.indicator ?_ measurableSet_Ioi
    refine ENNReal.measurable_ofReal.comp ?_
    unfold levySmirnovDensity
    exact ((measurable_const.mul (measurable_id.pow_const _)).mul
      (Real.continuous_exp.measurable.comp
        ((measurable_const.div (measurable_const.mul measurable_id)).neg)))
  have hprob : IsProbabilityMeasure levySmirnovMeasure := by
    refine ⟨?_⟩
    unfold levySmirnovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator measurableSet_Ioi]
    have h0 := lintegral_levySmirnov_laplace 0 le_rfl
    simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using h0
  have hsupp : levySmirnovMeasure (Set.Iic 0) = 0 := by
    unfold levySmirnovMeasure
    rw [withDensity_apply _ measurableSet_Iic]
    refine (setLIntegral_congr_fun measurableSet_Iic fun x hx => ?_).trans lintegral_zero
    have hnot : x ∉ Set.Ioi (0 : ℝ) := not_lt.mpr (Set.mem_Iic.mp hx)
    simp [Set.indicator_of_notMem hnot]
  have hlap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂levySmirnovMeasure = Real.exp (-lam ^ ((1 : ℝ) / 2)) := by
    intro lam hlam
    have hae_pos : ∀ᵐ u ∂levySmirnovMeasure, 0 < u := by
      rw [ae_iff]; simpa [Set.Iic, not_lt] using hsupp
    have hint : Integrable (fun u : ℝ => Real.exp (-lam * u)) levySmirnovMeasure := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1 ?_
      filter_upwards [hae_pos] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hlint : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-lam * u)) ∂levySmirnovMeasure =
        ENNReal.ofReal (Real.exp (-lam ^ ((1 : ℝ) / 2))) := by
      unfold levySmirnovMeasure
      have hg_meas : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-lam * u))) := by fun_prop
      rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hg_meas]
      have hrew : ((fun u : ℝ =>
            (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (levySmirnovDensity x)) u) *
            (fun u : ℝ => ENNReal.ofReal (Real.exp (-lam * u)))) =
          (Set.Ioi (0 : ℝ)).indicator (fun u =>
            ENNReal.ofReal (Real.exp (-lam * u) * levySmirnovDensity u)) := by
        funext u
        dsimp only [Pi.mul_apply]
        by_cases hu : 0 < u
        · simp only [Set.indicator, Set.mem_Ioi, if_pos hu]
          rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        · simp only [Set.indicator, Set.mem_Ioi, if_neg hu, zero_mul]
      rw [hrew, lintegral_indicator measurableSet_Ioi]
      exact lintegral_levySmirnov_laplace lam hlam
    have hof := ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
    rw [hlint] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le).mp hof
  exact ⟨hprob, hsupp, hlap⟩

/-- Explicit Poisson-kernel evaluation of each spatial lattice term at `α = 1`:
for `d ≥ 1`, `t > 0`, `r > 0`,
`∫⁻ u in (0, ∞), ofReal ((4π t^2 u)^(-d/2) * exp (-r^2/(4 t^2 u)) * p_{1/2}(u))
  = ofReal (Γ((d+1)/2) / π^((d+1)/2) * t * (t^2 + r^2)^(-(d+1)/2))`. -/
private lemma lintegral_spatial_term_alpha_one (d : ℕ) (hd : 1 ≤ d) (t r : ℝ)
    (ht : 0 < t) (hr : 0 < r) :
    ∫⁻ u in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((4 * Real.pi * t ^ 2 * u) ^ (-(d : ℝ) / 2) *
        Real.exp (-r ^ 2 / (4 * (t ^ 2 * u))) * levySmirnovDensity u) =
      ENNReal.ofReal (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        t * (t ^ 2 + r ^ 2) ^ (-(((d : ℝ) + 1) / 2))) := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  let A : ℝ := (t ^ 2 + r ^ 2) / (4 * t ^ 2)
  have hA : 0 < A := by positivity
  have himg : (fun v : ℝ => A / v) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact div_pos hA hv
    · intro hu; exact ⟨A / u, div_pos hA hu, div_div_cancel₀ hA.ne'⟩
  have hf' : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => A / x) (-(A / v ^ 2)) (Set.Ioi 0) v := by
    intro v hv
    have hv0 : 0 < v := hv
    have h1 : HasDerivWithinAt (fun x : ℝ => A / x) ((0 * v - A * 1) / v ^ 2) (Set.Ioi 0) v :=
      ((hasDerivAt_const v A).div (hasDerivAt_id v) hv0.ne').hasDerivWithinAt
    exact h1.congr_deriv (by ring)
  have hinj : Set.InjOn (fun v : ℝ => A / v) (Set.Ioi (0 : ℝ)) := by
    intro v₁ hv₁ v₂ hv₂ h
    have hv₁' : 0 < v₁ := hv₁
    have hv₂' : 0 < v₂ := hv₂
    have this := congrArg (fun z => z * v₁ * v₂) h
    dsimp at this
    field_simp at this
    exact this.symm
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hinj
    (fun u : ℝ => ENNReal.ofReal ((4 * Real.pi * t ^ 2 * u) ^ (-(d : ℝ) / 2) *
      Real.exp (-r ^ 2 / (4 * (t ^ 2 * u))) * levySmirnovDensity u))
  rw [himg] at hjac
  rw [hjac]
  let C : ℝ := Real.pi ^ (-(((d : ℝ) + 1) / 2)) * t * (t ^ 2 + r ^ 2) ^ (-(((d : ℝ) + 1) / 2))
  have hC_nonneg : 0 ≤ C := by positivity
  have hsimpl : ∀ v ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal |-(A / v ^ 2)| *
        ENNReal.ofReal ((4 * Real.pi * t ^ 2 * (A / v)) ^ (-(d : ℝ) / 2) *
          Real.exp (-r ^ 2 / (4 * (t ^ 2 * (A / v)))) * levySmirnovDensity (A / v)) =
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-v) * v ^ ((((d : ℝ) + 1) / 2) - 1)) := by
    intro v hv
    have hv0 : 0 < v := hv
    rw [abs_neg, abs_of_pos (div_pos hA (pow_pos hv0 2)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_nonneg]
    congr 1
    unfold levySmirnovDensity
    have hexp_sum : Real.exp (-r ^ 2 / (4 * (t ^ 2 * (A / v)))) *
        Real.exp (-(1 / (4 * (A / v)))) = Real.exp (-v) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [A]
      field_simp
      ring
    have h4πt : (4 * Real.pi * t ^ 2 * (A / v)) ^ (-(d : ℝ) / 2) =
        (4 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) * (A / v) ^ (-(d : ℝ) / 2) :=
      Real.mul_rpow (by positivity) (by positivity)
    have hAv : (A / v) ^ (-(d : ℝ) / 2) * (A / v) ^ (-(3 : ℝ) / 2) =
        (A / v) ^ (-(((d : ℝ) + 3) / 2)) := by
      rw [← Real.rpow_add (div_pos hA hv0)]
      congr 1; ring
    have hAv2 : (A / v ^ 2) * (A / v) ^ (-(((d : ℝ) + 3) / 2)) =
        A ^ (-(((d : ℝ) + 1) / 2)) * v ^ ((((d : ℝ) + 1) / 2) - 1) := by
      rw [Real.div_rpow hA.le hv0.le, div_eq_mul_inv (A ^ _),
        ← Real.rpow_neg hv0.le, neg_neg]
      have hA_pow : A * A ^ (-(((d : ℝ) + 3) / 2)) = A ^ (-(((d : ℝ) + 1) / 2)) := by
        conv_lhs => lhs; rw [← Real.rpow_one A]
        rw [← Real.rpow_add hA]; congr 1; ring
      have hv_pow : (v ^ 2)⁻¹ * v ^ (((d : ℝ) + 3) / 2) = v ^ ((((d : ℝ) + 1) / 2) - 1) := by
        rw [show (v ^ 2)⁻¹ = v ^ (-2 : ℝ) by rw [Real.rpow_neg hv0.le, Real.rpow_two],
          ← Real.rpow_add hv0]
        congr 1; ring
      calc
        A / v ^ 2 * (A ^ (-(((d : ℝ) + 3) / 2)) * v ^ (((d : ℝ) + 3) / 2))
            = (A * A ^ (-(((d : ℝ) + 3) / 2))) * ((v ^ 2)⁻¹ * v ^ (((d : ℝ) + 3) / 2)) := by ring
        _ = A ^ (-(((d : ℝ) + 1) / 2)) * v ^ ((((d : ℝ) + 1) / 2) - 1) := by rw [hA_pow, hv_pow]
    have hconst : (4 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) * (2 * Real.sqrt Real.pi)⁻¹ *
        A ^ (-(((d : ℝ) + 1) / 2)) = C := by
      dsimp [A, C]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) Real.pi_pos.le,
        Real.div_rpow (by positivity) (by positivity),
        div_eq_mul_inv ((t ^ 2 + r ^ 2) ^ _),
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * t ^ 2), neg_neg,
        Real.mul_rpow (by positivity) (by positivity),
        show (2 * Real.sqrt Real.pi)⁻¹ = (4 : ℝ) ^ (-(1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2) by
          rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le,
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
          ring]
      have h4 : (4 : ℝ) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ (-(1 : ℝ) / 2) *
          (4 : ℝ) ^ (((d : ℝ) + 1) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          show -(d : ℝ) / 2 + -(1 : ℝ) / 2 + ((d : ℝ) + 1) / 2 = 0 by ring, Real.rpow_zero]
      have hπ : Real.pi ^ (-(d : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2) =
          Real.pi ^ (-(((d : ℝ) + 1) / 2)) := by
        rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
      have ht_pow : (t ^ 2) ^ (-(d : ℝ) / 2) * (t ^ 2) ^ (((d : ℝ) + 1) / 2) = t := by
        rw [← Real.rpow_add (pow_pos ht 2),
          show -(d : ℝ) / 2 + ((d : ℝ) + 1) / 2 = (1 : ℝ) / 2 by ring,
          ← Real.rpow_two t, ← Real.rpow_mul ht.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Real.rpow_one]
      calc
        (4 : ℝ) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) * (t ^ 2) ^ (-(d : ℝ) / 2) *
            ((4 : ℝ) ^ (-(1 : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2)) *
            ((t ^ 2 + r ^ 2) ^ (-(((d : ℝ) + 1) / 2)) *
              ((4 : ℝ) ^ (((d : ℝ) + 1) / 2) * (t ^ 2) ^ (((d : ℝ) + 1) / 2)))
            = ((4 : ℝ) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ (-(1 : ℝ) / 2) * (4 : ℝ) ^ (((d : ℝ) + 1) / 2)) *
                (Real.pi ^ (-(d : ℝ) / 2) * Real.pi ^ (-(1 : ℝ) / 2)) *
                ((t ^ 2) ^ (-(d : ℝ) / 2) * (t ^ 2) ^ (((d : ℝ) + 1) / 2)) *
                (t ^ 2 + r ^ 2) ^ (-(((d : ℝ) + 1) / 2)) := by ring
        _ = Real.pi ^ (-(((d : ℝ) + 1) / 2)) * t * (t ^ 2 + r ^ 2) ^ (-(((d : ℝ) + 1) / 2)) := by
              rw [h4, hπ, ht_pow, one_mul]
    rw [h4πt]
    calc
      A / v ^ 2 * ((4 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) * (A / v) ^ (-(d : ℝ) / 2) *
          Real.exp (-r ^ 2 / (4 * (t ^ 2 * (A / v)))) *
          ((2 * Real.sqrt Real.pi)⁻¹ * (A / v) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / (4 * (A / v))))))
          = ((4 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) * (2 * Real.sqrt Real.pi)⁻¹) *
              (A / v ^ 2 * ((A / v) ^ (-(d : ℝ) / 2) * (A / v) ^ (-(3 : ℝ) / 2))) *
              (Real.exp (-r ^ 2 / (4 * (t ^ 2 * (A / v)))) * Real.exp (-(1 / (4 * (A / v))))) := by ring
      _ = ((4 * Real.pi * t ^ 2) ^ (-(d : ℝ) / 2) * (2 * Real.sqrt Real.pi)⁻¹ *
              A ^ (-(((d : ℝ) + 1) / 2))) *
            (Real.exp (-v) * v ^ ((((d : ℝ) + 1) / 2) - 1)) := by
            rw [hAv, hAv2, hexp_sum]; ring
      _ = C * (Real.exp (-v) * v ^ ((((d : ℝ) + 1) / 2) - 1)) := by rw [hconst]
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hsimpl),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gamma_integrand (((d : ℝ) + 1) / 2) (by positivity),
    ← ENNReal.ofReal_mul hC_nonneg]
  congr 1
  dsimp [C]
  rw [Real.rpow_neg Real.pi_pos.le, div_eq_mul_inv]
  ring

/-- Summability of `k ↦ (Γ(r + k) / k!) * x^k` for `r > 0` and `0 ≤ x < 1`. -/
private lemma summable_gamma_div_factorial_mul_pow (r x : ℝ) (hr : 0 < r)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ => Real.Gamma (r + (k : ℝ)) / (k.factorial : ℝ) * x ^ k) := by
  let a : ℕ → ℝ := fun k => Real.Gamma (r + (k : ℝ)) / (k.factorial : ℝ) * x ^ k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => by
    dsimp [a]
    exact mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Nat.cast_nonneg _))
      (pow_nonneg hx0 k)
  rcases hx0.eq_or_lt with rfl | hx_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    rw [zero_pow hk0, mul_zero]
  · let q : ℝ := (x + 1) / 2
    have hxq : x < q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hq0 : 0 < q := lt_trans hx_pos hxq
    obtain ⟨K, hK⟩ := exists_nat_ge ((r * x - q) / (q - x))
    have hstep : ∀ k : ℕ, K ≤ k → a (k + 1) ≤ q * a k := by
      intro k hk
      have hrat : a (k + 1) = ((r + (k : ℝ)) / ((k : ℝ) + 1) * x) * a k := by
        dsimp [a]
        have hΓ : Real.Gamma (r + ((k + 1 : ℕ) : ℝ)) = (r + (k : ℝ)) * Real.Gamma (r + (k : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity)]
        rw [hΓ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      rw [hrat]
      refine mul_le_mul_of_nonneg_right ?_ (ha_nonneg k)
      have hleK : (r * x - q) / (q - x) ≤ (k : ℝ) := le_trans hK (Nat.cast_le.mpr hk)
      have hlin : r * x - q ≤ (k : ℝ) * (q - x) := (div_le_iff₀ (sub_pos.mpr hxq)).mp hleK
      have hnum : (r + (k : ℝ)) * x ≤ q * ((k : ℝ) + 1) := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      exact hnum
    have hbound : ∀ m : ℕ, a (K + m) ≤ a K * q ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc
          a (K + (m + 1)) = a ((K + m) + 1) := by rw [Nat.add_assoc]
          _ ≤ q * a (K + m) := hstep (K + m) (Nat.le_add_right K m)
          _ ≤ q * (a K * q ^ m) := mul_le_mul_of_nonneg_left ih hq0.le
          _ = a K * q ^ (m + 1) := by rw [pow_succ]; ring
    rw [← summable_nat_add_iff K]
    exact Summable.of_nonneg_of_le
      (fun m => by simpa [a, Nat.add_comm] using ha_nonneg (K + m))
      (fun m => by simpa [a, Nat.add_comm] using hbound m)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (a K))

/-- Binomial power series via Gamma Dominated Convergence: for `r > 0` and `0 ≤ y < 1`,
`HasSum (fun k => (-1)^k * (Γ(r + k) / (k! * Γ(r))) * y^k) ((1 + y)^(-r))`. -/
private lemma hasSum_one_add_rpow_neg (r y : ℝ) (hr : 0 < r) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * (Real.Gamma (r + (k : ℝ)) /
        ((k.factorial : ℝ) * Real.Gamma r)) * y ^ k)
      ((1 + y) ^ (-r)) := by
  have hΓr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hsum_abs : Summable (fun k : ℕ =>
      |(-1 : ℝ) ^ k * (Real.Gamma (r + (k : ℝ)) /
        ((k.factorial : ℝ) * Real.Gamma r)) * y ^ k|) := by
    have hbase := (summable_gamma_div_factorial_mul_pow r y hr hy0 hy1).mul_left (Real.Gamma r)⁻¹
    refine hbase.congr fun k => ?_
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)),
      abs_of_nonneg (pow_nonneg hy0 k)]
    ring
  have hsum : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * (Real.Gamma (r + (k : ℝ)) /
        ((k.factorial : ℝ) * Real.Gamma r)) * y ^ k) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
  rw [hsum.hasSum_iff_tendsto_nat]
  -- Evaluate via `∫ u in (0, ∞), exp (-u) * u^(r-1) * (∑_{k < N} (-y u)^k / k!) du`
  have hdom_int : IntegrableOn (fun u : ℝ => Real.exp (-(1 - y) * u) * u ^ (r - 1))
      (Set.Ioi 0) volume :=
    (integrableOn_and_integral_exp_neg_mul_rpow r (1 - y) hr (by linarith)).1
  have hlim_val : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 + y) * u) * u ^ (r - 1) =
      Real.Gamma r * (1 + y) ^ (-r) :=
    (integrableOn_and_integral_exp_neg_mul_rpow r (1 + y) hr (by linarith)).2
  have hterm_int : ∀ k : ℕ,
      IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (r - 1) * ((-y * u) ^ k / (k.factorial : ℝ)))
        (Set.Ioi 0) volume ∧
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u) * u ^ (r - 1) * ((-y * u) ^ k / (k.factorial : ℝ)) =
        (-1 : ℝ) ^ k * (Real.Gamma (r + (k : ℝ)) / (k.factorial : ℝ)) * y ^ k := by
    intro k
    have hbase := integrableOn_gamma_integrand (r + (k : ℝ)) (by positivity)
    have hrew : ∀ u ∈ Set.Ioi (0 : ℝ),
        Real.exp (-u) * u ^ (r - 1) * ((-y * u) ^ k / (k.factorial : ℝ)) =
        ((-1 : ℝ) ^ k * y ^ k / (k.factorial : ℝ)) *
          (Real.exp (-u) * u ^ ((r + (k : ℝ)) - 1)) := by
      intro u hu
      have hupow : u ^ (r - 1) * u ^ k = u ^ ((r + (k : ℝ)) - 1) := by
        rw [← Real.rpow_natCast u k, ← Real.rpow_add hu]; congr 1; ring
      have hneg : (-y * u) ^ k = (-1 : ℝ) ^ k * y ^ k * u ^ k := by
        rw [show -y * u = (-1 * y) * u by ring, mul_pow, mul_pow]
      rw [hneg]
      calc
        Real.exp (-u) * u ^ (r - 1) * ((-1 : ℝ) ^ k * y ^ k * u ^ k / (k.factorial : ℝ))
            = ((-1 : ℝ) ^ k * y ^ k / (k.factorial : ℝ)) *
                (Real.exp (-u) * (u ^ (r - 1) * u ^ k)) := by ring
        _ = ((-1 : ℝ) ^ k * y ^ k / (k.factorial : ℝ)) *
              (Real.exp (-u) * u ^ ((r + (k : ℝ)) - 1)) := by rw [hupow]
    have hint_k : IntegrableOn
        (fun u : ℝ => Real.exp (-u) * u ^ (r - 1) * ((-y * u) ^ k / (k.factorial : ℝ)))
        (Set.Ioi 0) volume :=
      (hbase.const_mul _).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (hrew u hu).symm)
    have hval_k : ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u) * u ^ (r - 1) * ((-y * u) ^ k / (k.factorial : ℝ)) =
        (-1 : ℝ) ^ k * (Real.Gamma (r + (k : ℝ)) / (k.factorial : ℝ)) * y ^ k := by
      rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hrew),
        integral_const_mul, ← Real.Gamma_eq_integral (by positivity)]
      ring
    exact ⟨hint_k, hval_k⟩
  have hpart_eq : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (Real.Gamma (r + (k : ℝ)) / (k.factorial : ℝ)) * y ^ k) =
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u) * u ^ (r - 1) * (∑ k ∈ Finset.range N, (-y * u) ^ k / (k.factorial : ℝ)) := by
    intro N
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ fun k _ => (hterm_int k).1]
    refine Finset.sum_congr rfl fun k _ => (hterm_int k).2.symm
  have htend_int : Tendsto (fun N : ℕ =>
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u) * u ^ (r - 1) * (∑ k ∈ Finset.range N, (-y * u) ^ k / (k.factorial : ℝ)))
      atTop (nhds (Real.Gamma r * (1 + y) ^ (-r))) := by
    rw [← hlim_val]
    refine tendsto_integral_of_dominated_convergence
      (fun u => Real.exp (-(1 - y) * u) * u ^ (r - 1))
      (fun N => ?_) hdom_int (fun N => ?_) ?_
    · have hfin : IntegrableOn (fun u : ℝ =>
          ∑ k ∈ Finset.range N, Real.exp (-u) * u ^ (r - 1) * ((-y * u) ^ k / (k.factorial : ℝ)))
          (Set.Ioi 0) volume :=
        integrable_finset_sum _ fun k _ => (hterm_int k).1
      simpa only [Finset.mul_sum] using hfin.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))]
      have hsum_abs_le : |∑ k ∈ Finset.range N, (-y * u) ^ k / (k.factorial : ℝ)| ≤
          Real.exp (y * u) := by
        calc
          |∑ k ∈ Finset.range N, (-y * u) ^ k / (k.factorial : ℝ)|
              ≤ ∑ k ∈ Finset.range N, |(-y * u) ^ k / (k.factorial : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.range N, (y * u) ^ k / (k.factorial : ℝ) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [abs_div, abs_pow,
                  show |-y * u| = y * u by
                    rw [show -y * u = -(y * u) by ring, abs_neg, abs_of_nonneg (mul_nonneg hy0 hu.le)],
                  abs_of_nonneg (Nat.cast_nonneg k.factorial)]
          _ ≤ Real.exp (y * u) := Real.sum_le_exp_of_nonneg (mul_nonneg hy0 hu.le) N
      have hmul := mul_le_mul_of_nonneg_left hsum_abs_le
        (mul_nonneg (Real.exp_pos (-u)).le (Real.rpow_nonneg hu.le (r - 1)))
      have hexp_comb : Real.exp (-u) * u ^ (r - 1) * Real.exp (y * u) =
          Real.exp (-(1 - y) * u) * u ^ (r - 1) := by
        rw [mul_right_comm, ← Real.exp_add]
        congr 2; ring
      linarith
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_
      have hexp_lim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (-y * u) ^ k / (k.factorial : ℝ))
          atTop (nhds (Real.exp (-y * u))) := by
        have h := (Real.summable_pow_div_factorial (-y * u)).hasSum.tendsto_sum_nat
        have heq_tsum : (∑' n : ℕ, (-y * u) ^ n / (n.factorial : ℝ)) = Real.exp (-y * u) :=
          (congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) (-y * u)).symm
        rwa [heq_tsum] at h
      have hmul_lim := hexp_lim.const_mul (Real.exp (-u) * u ^ (r - 1))
      have heq : Real.exp (-u) * u ^ (r - 1) * Real.exp (-y * u) =
          Real.exp (-(1 + y) * u) * u ^ (r - 1) := by
        rw [mul_right_comm, ← Real.exp_add]
        congr 2; ring
      rwa [heq] at hmul_lim
  have htend_div := (htend_int.div_const (Real.Gamma r))
  rw [mul_div_cancel_left₀ _ hΓr.ne'] at htend_div
  refine htend_div.congr fun N => ?_
  rw [← hpart_eq N, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Exact closed form for `Γ(-(2k + 1)/2)`:
`Γ(-(2k + 1)/2) = (-1)^(k + 1) * 2^(2k + 1) * k! / (2k + 1)! * √π`. -/
private lemma gamma_neg_odd_half (k : ℕ) :
    Real.Gamma (-(((2 * k + 1 : ℕ) : ℝ)) / 2) =
      (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) /
        ((2 * k + 1).factorial : ℝ) * Real.sqrt Real.pi := by
  induction k with
  | zero =>
    have h1 := Real.Gamma_add_one (s := -(1 : ℝ) / 2) (by norm_num)
    have hhalf : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
    rw [hhalf, Real.Gamma_one_half_eq] at h1
    have hval : Real.Gamma (-(1 : ℝ) / 2) = -2 * Real.sqrt Real.pi := by linarith
    simpa using hval
  | succ k ih =>
    have hs : -(((2 * (k + 1) + 1 : ℕ) : ℝ)) / 2 ≠ 0 := by
      intro h
      have hp : (0 : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by positivity
      linarith
    have h1 := Real.Gamma_add_one hs
    have hshift : -(((2 * (k + 1) + 1 : ℕ) : ℝ)) / 2 + 1 = -(((2 * k + 1 : ℕ) : ℝ)) / 2 := by
      push_cast; ring
    rw [hshift, ih] at h1
    have hden : (2 * (k + 1) + 1 : ℝ) ≠ 0 := by positivity
    have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
        (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * ((2 * k + 1).factorial : ℝ) := by
      have hnat : (2 * (k + 1) + 1).factorial =
          (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
        have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
      exact_mod_cast hnat
    have hkf : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfact_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hsolve : Real.Gamma (-(((2 * (k + 1) + 1 : ℕ) : ℝ)) / 2) =
        (-2 / (2 * (k : ℝ) + 3)) *
          ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) /
            ((2 * k + 1).factorial : ℝ) * Real.sqrt Real.pi) := by
      have hcast : -(((2 * (k + 1) + 1 : ℕ) : ℝ)) / 2 = -(2 * (k : ℝ) + 3) / 2 := by
        push_cast; ring
      rw [hcast] at h1 ⊢
      have hmul := congrArg (fun z : ℝ => (-2 / (2 * (k : ℝ) + 3)) * z) h1
      calc
        Real.Gamma (-(2 * (k : ℝ) + 3) / 2)
            = (-2 / (2 * (k : ℝ) + 3)) *
                (-(2 * (k : ℝ) + 3) / 2 * Real.Gamma (-(2 * (k : ℝ) + 3) / 2)) := by
                  field_simp
        _ = (-2 / (2 * (k : ℝ) + 3)) *
              ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) /
                ((2 * k + 1).factorial : ℝ) * Real.sqrt Real.pi) := hmul.symm
    rw [hsolve, hfac, hkf, pow_succ (-1 : ℝ) (k + 1),
      show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
    field_simp [h2k3, h2k2, hfact_ne]
    ring

/-- Even-index coefficients `epsteinExpansionCoeff d Λ 1 (2 * (k + 1))` vanish identically. -/
private lemma epsteinExpansionCoeff_alpha_one_even
    (d : ℕ) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    epsteinExpansionCoeff d Λ 1 (2 * (k + 1)) = 0 := by
  unfold epsteinExpansionCoeff
  have harg : -(((2 * (k + 1) : ℕ) : ℝ) * 1) / 2 = -((k + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [harg, Real.Gamma_neg_nat_eq_zero]
  simp

/-- Odd-index coefficients `epsteinExpansionCoeff d Λ 1 (2 * k + 1)` simplify cleanly. -/
private lemma epsteinExpansionCoeff_alpha_one_odd
    (d : ℕ) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    epsteinExpansionCoeff d Λ 1 (2 * k + 1) =
      torusCovolume Λ *
        ((-1 : ℝ) ^ k / (k.factorial : ℝ) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
          Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) *
          epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) := by
  unfold epsteinExpansionCoeff
  simp only [mul_one]
  rw [gamma_neg_odd_half k]
  have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  have hsign : (-1 : ℝ) / (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ k := by
    rw [pow_succ]
    have hne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    field_simp [hne]
    linarith
  have hpow2 : (2 : ℝ) ^ ((2 * k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k + 1) :=
    Real.rpow_natCast 2 (2 * k + 1)
  have hπ : Real.pi ^ (-(d : ℝ) / 2) / Real.sqrt Real.pi = Real.pi ^ (-(((d : ℝ) + 1) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub Real.pi_pos]
    congr 1; ring
  have h2ne : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
  have hfn : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkfn : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hπne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsne : (-1 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hodd, hpow2]
  congr 1
  calc
    (-1 : ℝ) / ((2 * k + 1).factorial : ℝ) *
        ((2 : ℝ) ^ (2 * k + 1) * Real.pi ^ (-(d : ℝ) / 2)) *
        (Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) /
          ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) /
            ((2 * k + 1).factorial : ℝ) * Real.sqrt Real.pi)) *
        epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))
        = ((-1 : ℝ) / (-1 : ℝ) ^ (k + 1)) / (k.factorial : ℝ) *
            (Real.pi ^ (-(d : ℝ) / 2) / Real.sqrt Real.pi) *
            Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) *
            epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) := by
              field_simp [h2ne, hfn, hkfn, hπne, hsne]
    _ = (-1 : ℝ) ^ k / (k.factorial : ℝ) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
          Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) *
          epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) := by
            rw [hsign, hπ]

theorem epstein_zeta_critical_regime_alpha_one_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (∀ t : ℝ, |t| < shortestNonzeroLength Λ →
      Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) ∧
    (∀ t : ℝ, 0 < t → t < shortestNonzeroLength Λ →
      HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))
        (fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t)) ∧
    (∀ t : ℝ, shortestNonzeroLength Λ < |t| →
      ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hd)
  obtain ⟨hlpos, hlle⟩ := shortestNonzeroLength_pos_and_le d hd Λ
  set l : ℝ := shortestNonzeroLength Λ
  -- Strict positivity of `torusCovolume Λ` via Poisson inversion at `s = 1`
  have hcov_pos : 0 < torusCovolume Λ := by
    have hp1 := classicalThetaTrace_poisson_identity d hd Λ 1 one_pos
    have hth_pos : 0 < classicalThetaTrace Λ 1 := by
      rw [hp1.2.2.1]
      have hsp : 0 ≤ spectralNonzeroSum Λ 1 := tsum_nonneg fun _ => (Real.exp_pos _).le
      linarith
    have hfac1 : 0 < (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hfac2 : 0 < 1 + dualSpatialNonzeroSum Λ 1 := by
      have hsp : 0 ≤ dualSpatialNonzeroSum Λ 1 := tsum_nonneg fun _ => (Real.exp_pos _).le
      linarith
    have heq : classicalThetaTrace Λ 1 =
        torusCovolume Λ * ((4 * Real.pi * 1) ^ (-(d : ℝ) / 2) * (1 + dualSpatialNonzeroSum Λ 1)) := by
      rw [hp1.2.2.2]; ring
    nlinarith [mul_pos hfac1 hfac2]
  -- Epstein zeta baseline at `s = d + 1 > d`
  obtain ⟨hsum_ζ, hζ_pos, hζ_tail⟩ := epsteinZeta_summable_and_bound d hd Λ ((d : ℝ) + 1) (by linarith)
  have heven_inj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
  -- 1. Unconditional convergence for `|t| < l`
  have hconv : ∀ t : ℝ, |t| < l →
      Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1)) := by
    intro t ht
    have hsupp : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ => 2 * k) →
        epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1) = 0 := by
      intro m hm
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd ⟨k, show 2 * k = k + k by ring⟩ hm
      · have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [heq, epsteinExpansionCoeff_alpha_one_even, zero_mul]
    rw [← heven_inj.summable_iff hsupp]
    let C : ℝ := torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
      epsteinZeta Λ ((d : ℝ) + 1) * |t|
    have hC0 : 0 ≤ C := by positivity
    have hratio : (|t| / l) ^ 2 < 1 := by
      have h1 : |t| / l < 1 := (div_lt_one hlpos).mpr ht
      have h0 : 0 ≤ |t| / l := div_nonneg (abs_nonneg t) hlpos.le
      nlinarith
    have hdom := (summable_gamma_div_factorial_mul_pow (((d : ℝ) + 1) / 2) ((|t| / l) ^ 2)
      (by positivity) (sq_nonneg _) hratio).mul_left C
    refine Summable.of_norm_bounded (g := fun k => C *
        (Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) / (k.factorial : ℝ) * ((|t| / l) ^ 2) ^ k))
      hdom (fun k => ?_)
    change |epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1)| ≤ _
    rw [epsteinExpansionCoeff_alpha_one_odd]
    have hζ_le : epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) ≤
        l ^ (-(2 * (k : ℝ))) * epsteinZeta Λ ((d : ℝ) + 1) := by
      have h := hζ_tail ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) (by push_cast; linarith)
      have hexp : ((d : ℝ) + 1) - ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) = -(2 * (k : ℝ)) := by
        push_cast; ring
      rwa [hexp] at h
    have hζ_nonneg : 0 ≤ epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) :=
      tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hΓ_eq : ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2 = ((d : ℝ) + 1) / 2 + (k : ℝ) := by
      push_cast; ring
    rw [hΓ_eq]
    have habs_eq : |torusCovolume Λ * ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
        Real.pi ^ (-(((d : ℝ) + 1) / 2)) * Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) *
        epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) * t ^ (2 * k + 1)| =
        torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
        (Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) / (k.factorial : ℝ)) *
        epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) * |t| ^ (2 * k + 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
        abs_neg, abs_one, one_pow,
        abs_of_pos hcov_pos,
        abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _),
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
        abs_of_nonneg hζ_nonneg]
      ring
    rw [habs_eq]
    have hmul := mul_le_mul_of_nonneg_left hζ_le
      (mul_nonneg (mul_nonneg hcov_pos.le (Real.rpow_nonneg Real.pi_pos.le (-(((d : ℝ) + 1) / 2))))
        (div_nonneg (Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + 1) / 2 + (k : ℝ))).le
          (Nat.cast_nonneg k.factorial)))
    have hmul2 := mul_le_mul_of_nonneg_right hmul (pow_nonneg (abs_nonneg t) (2 * k + 1))
    refine le_trans hmul2 ?_
    have hl_pow : l ^ (-(2 * (k : ℝ))) = (l ^ 2)⁻¹ ^ k := by
      rw [Real.rpow_neg hlpos.le, Real.rpow_mul hlpos.le, Real.rpow_two,
        Real.rpow_natCast, inv_pow]
    have hdiv : ((|t| / l) ^ 2) ^ k = (|t| ^ 2) ^ k * (l ^ 2)⁻¹ ^ k := by
      rw [div_pow, div_pow, div_eq_mul_inv, inv_pow]
    have htpow : |t| ^ (2 * k + 1) = |t| * (|t| ^ 2) ^ k := by
      rw [pow_succ, pow_mul]; ring
    rw [hl_pow, htpow, hdiv]
    dsimp [C]
    ring_nf
    exact le_rfl
  -- 2. Exact `HasSum` identity for `0 < t < l`
  have hhasSum : ∀ t : ℝ, 0 < t → t < l →
      HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))
        (fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t) := by
    intro t ht htl
    haveI : Countable Λ := countable_of_isZLattice_7B Λ
    have hμ : IsStableSubordinatorMeasure 1 levySmirnovMeasure :=
      isStableSubordinatorMeasure_levySmirnov
    haveI : IsProbabilityMeasure levySmirnovMeasure := hμ.isProb
    -- Step A: Express `Z_{Λ,1}(t) - Weyl_{Λ,1}(t)` as the spatial `tsum` of Poisson kernels
    obtain ⟨_, hInt_theta, hsub⟩ :=
      fractionalHeatTrace_subordination d hd Λ 1 one_pos one_lt_two levySmirnovMeasure hμ t ht
    obtain ⟨_, _, hweyl_int, _⟩ :=
      scale_split_dual_trace_identity d hd Λ 1 one_pos one_lt_two levySmirnovMeasure hμ t ht 1 one_pos
    let W : ℝ → ℝ := fun u =>
      torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / 1) * u) ^ (-(d : ℝ) / 2)
    have hW_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W u := fun u hu => by
      have hu0 : 0 < u := hu
      dsimp [W]; exact mul_nonneg hcov_pos.le (Real.rpow_nonneg (by positivity) _)
    have hpoisson_Ioi : ∀ u ∈ Set.Ioi (0 : ℝ),
        classicalThetaTrace Λ (t ^ ((2 : ℝ) / 1) * u) =
          W u * (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / 1) * u)) := by
      intro u hu
      have hs : 0 < t ^ ((2 : ℝ) / 1) * u := mul_pos (Real.rpow_pos_of_pos ht _) hu
      have h := (classicalThetaTrace_poisson_identity d hd Λ (t ^ ((2 : ℝ) / 1) * u) hs).2.2.2
      dsimp [W]
      simpa [mul_assoc] using h
    have hInt_W : IntegrableOn W (Set.Ioi 0) levySmirnovMeasure := by
      refine hInt_theta.mono'
        ((measurable_const.mul ((measurable_const.mul measurable_id).pow_const _)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      rw [hpoisson_Ioi u hu, Real.norm_eq_abs, abs_of_nonneg (hW_nonneg u hu)]
      have hsp0 : 0 ≤ dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / 1) * u) :=
        tsum_nonneg fun _ => (Real.exp_pos _).le
      have hW0 := hW_nonneg u hu
      nlinarith
    have hInt_sp : IntegrableOn (fun u : ℝ =>
        W u * dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / 1) * u)) (Set.Ioi 0) levySmirnovMeasure := by
      refine (hInt_theta.sub hInt_W).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      dsimp only [Pi.sub_apply]
      rw [hpoisson_Ioi u hu]; ring
    have hdiff_int : fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t =
        ∫ u in Set.Ioi 0, W u * dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / 1) * u) ∂levySmirnovMeasure := by
      rw [hsub, ← hweyl_int, ← integral_sub hInt_theta hInt_W]
      refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      dsimp only
      rw [hpoisson_Ioi u hu]; ring
    -- Convert to `lintegral`, swap with `tsum`, and evaluate each Poisson kernel term
    let Pterm : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } → ℝ := fun n =>
      torusCovolume Λ *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          t * (t ^ 2 + ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)))
    have hPterm_nonneg : ∀ n, 0 ≤ Pterm n := fun n => by
      dsimp [Pterm]
      exact mul_nonneg hcov_pos.le (mul_nonneg (mul_nonneg
        (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.rpow_nonneg Real.pi_pos.le _))
        ht.le) (Real.rpow_nonneg (by positivity) _))
    have hPterm_sum : Summable Pterm := by
      have hdom := hsum_ζ.mul_left
        (torusCovolume Λ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) * t))
      refine Summable.of_nonneg_of_le hPterm_nonneg (fun n => ?_) hdom
      dsimp [Pterm]
      have hn_pos : 0 < ‖(n : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr n.2
      have hle : (t ^ 2 + ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) ≤
          ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (pow_pos hn_pos 2)
          (le_add_of_nonneg_left (sq_nonneg t)) (by linarith : -(((d : ℝ) + 1) / 2) ≤ 0)
        have h2 : (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) =
            ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        rwa [h2] at h1
      have hfac : 0 ≤ torusCovolume Λ *
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) * t) := by
        exact mul_nonneg hcov_pos.le (mul_nonneg
          (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.rpow_nonneg Real.pi_pos.le _))
          ht.le)
      have := mul_le_mul_of_nonneg_left hle hfac
      linarith
    have hdiff_eq_tsum : fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t = ∑' n, Pterm n := by
      have hnonneg_sp : ∀ᵐ u ∂(levySmirnovMeasure.restrict (Set.Ioi 0)),
          0 ≤ W u * dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / 1) * u) :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
          mul_nonneg (hW_nonneg u hu) (tsum_nonneg fun _ => (Real.exp_pos _).le)
      have hof := ofReal_integral_eq_lintegral_ofReal hInt_sp hnonneg_sp
      rw [← hdiff_int] at hof
      have hw_meas : Measurable (fun u : ℝ =>
          (Set.Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (levySmirnovDensity x)) u) := by
        refine Measurable.indicator ?_ measurableSet_Ioi
        refine ENNReal.measurable_ofReal.comp ?_
        unfold levySmirnovDensity
        exact ((measurable_const.mul (measurable_id.pow_const _)).mul
          (Real.continuous_exp.measurable.comp
            ((measurable_const.div (measurable_const.mul measurable_id)).neg)))
      have hlint_eq :
          ∫⁻ u in Set.Ioi 0,
            ENNReal.ofReal (W u * dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / 1) * u)) ∂levySmirnovMeasure =
          ENNReal.ofReal (∑' n, Pterm n) := by
        have hmu_restr : levySmirnovMeasure.restrict (Set.Ioi 0) = levySmirnovMeasure :=
          Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa [Set.Ioi, Set.Iic, not_lt] using hμ.supported_pos)
        rw [hmu_restr]
        unfold levySmirnovMeasure
        have hsp_meas : Measurable (fun u : ℝ =>
            ENNReal.ofReal (W u * dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / 1) * u))) := by
          unfold dualSpatialNonzeroSum
          refine ENNReal.measurable_ofReal.comp ((measurable_const.mul
            ((measurable_const.mul measurable_id).pow_const _)).mul (Measurable.tsum fun _ => ?_))
          exact Real.continuous_exp.measurable.comp
            (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id)))
        rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hsp_meas]
        have hrew_ind : ∀ u : ℝ,
            ((fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator
                (fun x => ENNReal.ofReal (levySmirnovDensity x)) u) *
              (fun u : ℝ => ENNReal.ofReal
                (W u * dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / 1) * u)))) u =
            (Set.Ioi (0 : ℝ)).indicator (fun u =>
              ∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
                ENNReal.ofReal (torusCovolume Λ) *
                  ENNReal.ofReal ((4 * Real.pi * t ^ 2 * u) ^ (-(d : ℝ) / 2) *
                    Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ 2 * u))) *
                    levySmirnovDensity u)) u := by
          intro u
          dsimp only [Pi.mul_apply]
          by_cases hu : 0 < u
          · simp only [Set.indicator, Set.mem_Ioi, if_pos hu]
            have ht2 : t ^ ((2 : ℝ) / 1) = t ^ 2 := by rw [div_one, Real.rpow_two]
            have hsum_u := (classicalThetaTrace_poisson_identity d hd Λ (t ^ 2 * u) (by positivity)).2.1
            unfold dualSpatialNonzeroSum
            rw [ht2, ENNReal.ofReal_mul (hW_nonneg u hu),
              ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum_u,
              ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun n => ?_
            have hld0 : 0 ≤ levySmirnovDensity u := by unfold levySmirnovDensity; positivity
            dsimp [W]
            rw [ht2, ENNReal.ofReal_mul hcov_pos.le,
              mul_assoc (ENNReal.ofReal (torusCovolume Λ)),
              mul_left_comm (ENNReal.ofReal (levySmirnovDensity u))
                (ENNReal.ofReal (torusCovolume Λ))]
            congr 1
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
              ← ENNReal.ofReal_mul hld0]
            congr 1; ring
          · simp only [Set.indicator, Set.mem_Ioi, if_neg hu, zero_mul]
        simp_rw [hrew_ind]
        rw [lintegral_indicator measurableSet_Ioi, lintegral_tsum]
        · have hterm_eval : ∀ n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
              ∫⁻ u in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (torusCovolume Λ) *
                  ENNReal.ofReal ((4 * Real.pi * t ^ 2 * u) ^ (-(d : ℝ) / 2) *
                    Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * (t ^ 2 * u))) *
                    levySmirnovDensity u) =
              ENNReal.ofReal (Pterm n) := by
            intro n
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_spatial_term_alpha_one d hd t ‖(n : EuclideanSpace ℝ (Fin d))‖ ht
                (norm_pos_iff.mpr n.2),
              ← ENNReal.ofReal_mul hcov_pos.le]
          simp_rw [hterm_eval]
          exact (ENNReal.ofReal_tsum_of_nonneg hPterm_nonneg hPterm_sum).symm
        · intro n
          refine (measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)).aemeasurable
          unfold levySmirnovDensity
          exact ((((measurable_const.mul measurable_id).pow_const _).mul
            (Real.continuous_exp.measurable.comp
              (measurable_const.div (measurable_const.mul (measurable_const.mul measurable_id))))).mul
            ((measurable_const.mul (measurable_id.pow_const _)).mul
              (Real.continuous_exp.measurable.comp
                ((measurable_const.div (measurable_const.mul measurable_id)).neg))))
      rw [hlint_eq] at hof
      have hdiff_nonneg : 0 ≤ fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t := by
        rw [hdiff_int]; exact integral_nonneg_of_ae hnonneg_sp
      exact (ENNReal.ofReal_eq_ofReal_iff hdiff_nonneg (tsum_nonneg hPterm_nonneg)).mp hof
    -- Step B: Expand each `Pterm n` into its convergent binomial series and swap sums
    let a : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } → ℕ → ℝ := fun n k =>
      torusCovolume Λ *
        ((-1 : ℝ) ^ k / (k.factorial : ℝ) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
          Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) *
          ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) *
          t ^ (2 * k + 1))
    have ha_row : ∀ n, HasSum (fun k : ℕ => a n k) (Pterm n) := by
      intro n
      have hn_pos : 0 < ‖(n : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr n.2
      have hln : l ≤ ‖(n : EuclideanSpace ℝ (Fin d))‖ :=
        hlle (n.1 : EuclideanSpace ℝ (Fin d)) n.1.2 n.2
      have hy_lt : t ^ 2 / ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 < 1 := by
        rw [div_lt_one (pow_pos hn_pos 2)]
        exact pow_lt_pow_left₀ (lt_of_lt_of_le htl hln) ht.le (by norm_num)
      have hbin := hasSum_one_add_rpow_neg (((d : ℝ) + 1) / 2)
        (t ^ 2 / ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) (by positivity) (by positivity) hy_lt
      let factor : ℝ := torusCovolume Λ *
        (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
          t * ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)))
      have hmul := hbin.mul_left factor
      have hsum_val : factor * (1 + t ^ 2 / ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^
          (-(((d : ℝ) + 1) / 2)) = Pterm n := by
        dsimp [factor, Pterm]
        have h1 : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) *
            (1 + t ^ 2 / ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) =
            (t ^ 2 + ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) := by
          have hsq : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) =
              (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) := by
            rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
          rw [hsq, ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          field_simp [hn_pos.ne']
          ring
        calc
          torusCovolume Λ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
              t * ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1))) *
              (1 + t ^ 2 / ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2))
              = torusCovolume Λ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
                  t * (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) *
                    (1 + t ^ 2 / ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)))) := by ring
          _ = torusCovolume Λ * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
                t * (t ^ 2 + ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2))) := by
                  rw [h1]
      rw [hsum_val] at hmul
      refine hmul.congr_fun fun k => ?_
      dsimp [factor, a]
      have hΓne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hΓarg : ((d : ℝ) + 1) / 2 + (k : ℝ) = ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2 := by
        push_cast; ring
      have hπinv : (Real.pi ^ (((d : ℝ) + 1) / 2))⁻¹ = Real.pi ^ (-(((d : ℝ) + 1) / 2)) :=
        (Real.rpow_neg Real.pi_pos.le _).symm
      have hnpow : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) *
          ((‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ k)⁻¹ =
          ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) := by
        rw [← pow_mul, ← Real.rpow_natCast _ (2 * k), ← Real.rpow_neg hn_pos.le,
          ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring
      have htpow : t * (t ^ 2) ^ k = t ^ (2 * k + 1) := by
        rw [← pow_mul, pow_succ]; ring
      rw [hΓarg, div_pow, div_eq_mul_inv (Real.Gamma _), hπinv,
        div_eq_mul_inv ((t ^ 2) ^ k)]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      exact (calc
        torusCovolume Λ * (Real.Gamma (((d : ℝ) + 1) / 2) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
            t * ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1))) *
            ((-1 : ℝ) ^ k * (Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) /
              ((k.factorial : ℝ) * Real.Gamma (((d : ℝ) + 1) / 2))) *
              ((t ^ 2) ^ k * ((‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ k)⁻¹))
            = torusCovolume Λ * ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
                Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
                Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) *
                (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) *
                  ((‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2) ^ k)⁻¹) *
                (t * (t ^ 2) ^ k)) := by
                  field_simp [hΓne, hkf]
        _ = torusCovolume Λ * ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
              Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
              Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) *
              ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) *
              t ^ (2 * k + 1)) := by rw [hnpow, htpow]).symm
    -- Product summability of `Function.uncurry a`
    have hprod_sum : Summable (Function.uncurry a) := by
      have hratio : (t / l) ^ 2 < 1 := by
        have h1 : t / l < 1 := (div_lt_one hlpos).mpr htl
        have h0 : 0 ≤ t / l := div_nonneg ht.le hlpos.le
        nlinarith
      have hg_sum := (summable_gamma_div_factorial_mul_pow (((d : ℝ) + 1) / 2) ((t / l) ^ 2)
        (by positivity) (sq_nonneg _) hratio).mul_left
        (torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * t)
      have hdom := hsum_ζ.mul_of_nonneg hg_sum
        (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        (fun k => mul_nonneg (by positivity)
          (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Nat.cast_nonneg _))
            (pow_nonneg (sq_nonneg _) k)))
      refine Summable.of_norm_bounded hdom fun ⟨n, k⟩ => ?_
      change |a n k| ≤ _
      dsimp [a]
      have hn_pos : 0 < ‖(n : EuclideanSpace ℝ (Fin d))‖ := norm_pos_iff.mpr n.2
      have hln : l ≤ ‖(n : EuclideanSpace ℝ (Fin d))‖ :=
        hlle (n.1 : EuclideanSpace ℝ (Fin d)) n.1.2 n.2
      have hΓarg : ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2 = ((d : ℝ) + 1) / 2 + (k : ℝ) := by
        push_cast; ring
      rw [hΓarg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
        abs_neg, abs_one, one_pow,
        abs_of_pos hcov_pos,
        abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _),
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
        abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
        abs_of_pos (pow_pos ht _)]
      have htail_n : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) ≤
          ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) * (l ^ 2)⁻¹ ^ k := by
        have h1 : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-(2 * (k : ℝ))) ≤ l ^ (-(2 * (k : ℝ))) :=
          Real.rpow_le_rpow_of_nonpos hlpos hln (by linarith)
        have h2 : l ^ (-(2 * (k : ℝ))) = (l ^ 2)⁻¹ ^ k := by
          rw [Real.rpow_neg hlpos.le, Real.rpow_mul hlpos.le, Real.rpow_two,
            Real.rpow_natCast, inv_pow]
        have h3 : ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) =
            ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) *
              ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-(2 * (k : ℝ))) := by
          rw [← Real.rpow_add hn_pos]; congr 1; push_cast; ring
        rw [h3, ← h2]
        exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn_pos.le _)
      have hfac_nonneg : 0 ≤ torusCovolume Λ *
          (1 / (k.factorial : ℝ) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
            Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ))) * t ^ (2 * k + 1) := by
        exact mul_nonneg (mul_nonneg hcov_pos.le (by positivity)) (pow_nonneg ht.le _)
      have hstep := mul_le_mul_of_nonneg_left htail_n hfac_nonneg
      calc
        torusCovolume Λ * (1 / (k.factorial : ℝ) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
            Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) *
            ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) *
            t ^ (2 * k + 1))
            = (torusCovolume Λ * (1 / (k.factorial : ℝ) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
                Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ))) * t ^ (2 * k + 1)) *
                ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) := by ring
        _ ≤ (torusCovolume Λ * (1 / (k.factorial : ℝ) * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
                Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ))) * t ^ (2 * k + 1)) *
                (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) * (l ^ 2)⁻¹ ^ k) := hstep
        _ = ‖(n : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + 1)) *
              (torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) * t *
                (Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) / (k.factorial : ℝ) *
                  ((t / l) ^ 2) ^ k)) := by
              rw [div_pow, div_pow, div_eq_mul_inv ((t ^ 2) ^ k), inv_pow, pow_succ, pow_mul]; ring
    -- Swap sums and identify each `k`-column with `epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1)`
    have hcol : ∀ k : ℕ, ∑' n, a n k = epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1) := by
      intro k
      rw [epsteinExpansionCoeff_alpha_one_odd, epsteinZeta]
      let K : ℝ := torusCovolume Λ * ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
        Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
        Real.Gamma (((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2) * t ^ (2 * k + 1))
      have hrew : (fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } => a n k) =
          fun n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
            K * ‖(n.1 : EuclideanSpace ℝ (Fin d))‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) := by
        funext n; dsimp [a, K]; ring
      rw [hrew, tsum_mul_left]
      dsimp [K]; ring
    have htsum_eq : ∑' k : ℕ, epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1) =
        fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t := by
      rw [hdiff_eq_tsum]
      calc
        ∑' k : ℕ, epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1)
            = ∑' k : ℕ, ∑' n, a n k := by simp_rw [← hcol]
        _ = ∑' n, ∑' k : ℕ, a n k := Summable.tsum_comm hprod_sum
        _ = ∑' n, Pterm n := tsum_congr fun n => (ha_row n).tsum_eq
    have hsupp : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ => 2 * k) →
        epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1) = 0 := by
      intro m hm
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd ⟨k, show 2 * k = k + k by ring⟩ hm
      · have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
        rw [heq, epsteinExpansionCoeff_alpha_one_even, zero_mul]
    have hsum_full := hconv t (by rwa [abs_of_pos ht])
    have hsum_even : Summable (fun k : ℕ =>
        epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1)) :=
      (heven_inj.summable_iff hsupp).mpr hsum_full
    have hhasSum_even : HasSum (fun k : ℕ =>
        epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1))
        (fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t) := by
      rw [← htsum_eq]; exact hsum_even.hasSum
    exact (heven_inj.hasSum_iff hsupp).mp hhasSum_even
  -- 3. Divergence for `|t| > l`
  have hdiv : ∀ t : ℝ, l < |t| →
      ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1)) := by
    intro t ht hsum_t
    let S : Set ℝ := { r : ℝ | ∃ v ∈ Λ, v ≠ 0 ∧ r = ‖v‖ }
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hl0 : l = 0 := by
        dsimp [l, shortestNonzeroLength]
        change sInf S = 0
        rw [hempty, Real.sInf_empty]
      linarith
    have hS_bdd : BddBelow S := ⟨0, by rintro r ⟨v, _, _, rfl⟩; exact norm_nonneg v⟩
    obtain ⟨r₀, ⟨v₀, hv₀L, hv₀ne, rfl⟩, hr₀_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp ht
    let n₀ : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 } := ⟨⟨v₀, hv₀L⟩, hv₀ne⟩
    have hn₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀ne
    -- Lower bound `Γ((d+1)/2 + k) / k! ≥ Γ((d+1)/2)` for all `k`
    have hΓ_lb : ∀ k : ℕ, Real.Gamma (((d : ℝ) + 1) / 2) ≤
        Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) / (k.factorial : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hΓs : Real.Gamma (((d : ℝ) + 1) / 2 + ((k + 1 : ℕ) : ℝ)) =
            (((d : ℝ) + 1) / 2 + (k : ℝ)) * Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity)]
        rw [hΓs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hge1 : (1 : ℝ) ≤ (((d : ℝ) + 1) / 2 + (k : ℝ)) / ((k : ℝ) + 1) := by
          rw [one_le_div (by positivity)]
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        have hrew : (((d : ℝ) + 1) / 2 + (k : ℝ)) * Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) /
            (((k : ℝ) + 1) * (k.factorial : ℝ)) =
            ((((d : ℝ) + 1) / 2 + (k : ℝ)) / ((k : ℝ) + 1)) *
              (Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) / (k.factorial : ℝ)) := by
          field_simp
        rw [hrew]
        exact le_trans ih (le_mul_of_one_le_left
          (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Nat.cast_nonneg _)) hge1)
    let C₀ : ℝ := torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
      Real.Gamma (((d : ℝ) + 1) / 2) * ‖v₀‖ ^ (-((d : ℝ) + 1)) * |t|
    have hC₀_pos : 0 < C₀ := by
      dsimp [C₀]
      have ht_pos : 0 < |t| := lt_trans hlpos ht
      have hΓ : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have hterm_lb : ∀ k : ℕ,
        C₀ ≤ |epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1)| := by
      intro k
      rw [epsteinExpansionCoeff_alpha_one_odd]
      have hsum_k := (epsteinZeta_summable_and_bound d hd Λ
        ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) (by push_cast; linarith)).1
      have hζ_lb : ‖v₀‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) ≤
          epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) :=
        hsum_k.le_tsum n₀ fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
      have hζ_nonneg : 0 ≤ epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) :=
        tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      have hΓ_eq : ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) / 2 = ((d : ℝ) + 1) / 2 + (k : ℝ) := by
        push_cast; ring
      rw [hΓ_eq]
      have habs_eq : |torusCovolume Λ * ((-1 : ℝ) ^ k / (k.factorial : ℝ) *
          Real.pi ^ (-(((d : ℝ) + 1) / 2)) * Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) *
          epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) * t ^ (2 * k + 1)| =
          torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
          (Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) / (k.factorial : ℝ)) *
          epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) * |t| ^ (2 * k + 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
          abs_neg, abs_one, one_pow,
          abs_of_pos hcov_pos,
          abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _),
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
          abs_of_nonneg hζ_nonneg]
        ring
      rw [habs_eq]
      have hratio_ge1 : (1 : ℝ) ≤ (|t| / ‖v₀‖) ^ (2 * k) :=
        one_le_pow₀ ((one_le_div hn₀_pos).mpr hr₀_lt.le)
      have hpow_eq : ‖v₀‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) * |t| ^ (2 * k + 1) =
          (‖v₀‖ ^ (-((d : ℝ) + 1)) * |t|) * (|t| / ‖v₀‖) ^ (2 * k) := by
        have h1 : ‖v₀‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) =
            ‖v₀‖ ^ (-((d : ℝ) + 1)) * (‖v₀‖ ^ (2 * k))⁻¹ := by
          rw [← Real.rpow_natCast ‖v₀‖ (2 * k), ← Real.rpow_neg hn₀_pos.le,
            ← Real.rpow_add hn₀_pos]
          congr 1; push_cast; ring
        rw [h1, pow_succ, div_pow, div_eq_mul_inv]
        ring
      have hstep1 : torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
          Real.Gamma (((d : ℝ) + 1) / 2) *
          (‖v₀‖ ^ (-((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ))) * |t| ^ (2 * k + 1)) ≤
          torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
          (Real.Gamma (((d : ℝ) + 1) / 2 + (k : ℝ)) / (k.factorial : ℝ)) *
          epsteinZeta Λ ((d : ℝ) + ((2 * k + 1 : ℕ) : ℝ)) * |t| ^ (2 * k + 1) := by
        have hA := mul_le_mul (hΓ_lb k) hζ_lb
          (Real.rpow_nonneg hn₀_pos.le _)
          (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Nat.cast_nonneg _))
        have hB := mul_le_mul_of_nonneg_left hA
          (mul_nonneg hcov_pos.le (Real.rpow_nonneg Real.pi_pos.le (-(((d : ℝ) + 1) / 2))))
        have hC := mul_le_mul_of_nonneg_right hB (pow_nonneg (abs_nonneg t) (2 * k + 1))
        linarith
      rw [hpow_eq] at hstep1
      have hstep0 : C₀ ≤ torusCovolume Λ * Real.pi ^ (-(((d : ℝ) + 1) / 2)) *
          Real.Gamma (((d : ℝ) + 1) / 2) *
          ((‖v₀‖ ^ (-((d : ℝ) + 1)) * |t|) * (|t| / ‖v₀‖) ^ (2 * k)) := by
        have := le_mul_of_one_le_right hC₀_pos.le hratio_ge1
        dsimp [C₀] at this ⊢
        linarith
      exact le_trans hstep0 hstep1
    have htend0 : Tendsto (fun k : ℕ =>
        |epsteinExpansionCoeff d Λ 1 (2 * k + 1) * t ^ (2 * k + 1)|) atTop (nhds 0) := by
      have h1 := hsum_t.tendsto_atTop_zero.abs
      have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
        Filter.tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
      simpa [Function.comp_def] using h1.comp h2
    have h0_ge : C₀ ≤ 0 := ge_of_tendsto' htend0 hterm_lb
    linarith
  exact ⟨hconv, hhasSum, hdiv⟩

end FractionalTorusHeatTrace

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (∀ t : ℝ, |t| < FractionalTorusHeatTrace.shortestNonzeroLength Λ →
      Summable (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) ∧
    (∀ t : ℝ, 0 < t → t < FractionalTorusHeatTrace.shortestNonzeroLength Λ →
      HasSum (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))
        (FractionalTorusHeatTrace.fractionalHeatTrace Λ 1 t - FractionalTorusHeatTrace.weylLeadingTerm d Λ 1 t)) ∧
    (∀ t : ℝ, FractionalTorusHeatTrace.shortestNonzeroLength Λ < |t| →
      ¬ Summable (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) := by
  exact FractionalTorusHeatTrace.epstein_zeta_critical_regime_alpha_one_proof d hd Λ
