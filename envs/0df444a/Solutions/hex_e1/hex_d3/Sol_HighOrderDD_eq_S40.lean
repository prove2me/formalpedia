-- Prove2me | solution 1 for HighOrderDD.eq_S40
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-11T05:16:14.341952+00:00
-- url     : https://prove2.me/submissions/45427306-7c24-41aa-9dcb-6620006e87cf

import Mathlib
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching
import Definitions.hex_7d.hex_d2.Def_HighOrderDD_Filter

/- Audited component: TaylorCore.lean -/

open scoped BigOperators Interval
open Set

lemma iterDeriv_expLine (q : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
      fun (x : ℝ) => (Complex.I * (q : ℂ)) ^ n * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      apply HasDerivAt.deriv
      have hx : HasDerivAt (fun x : ℝ => Complex.I * (q : ℂ) * (x : ℂ))
          (Complex.I * (q : ℂ)) x := by
        simpa only [id_eq, mul_one] using!
          ((hasDerivAt_id (x : ℂ)).const_mul (Complex.I * (q : ℂ))).comp_ofReal
      convert (hx.cexp.const_mul ((Complex.I * (q : ℂ)) ^ n)) using 1
      · rfl
      · rw [pow_succ]
        ring


lemma iterF_expLine (q : ℝ) (n : ℕ) (x τ : ℝ) :
    iteratedFDeriv ℝ n (fun x : ℝ => Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x
        (fun _ => τ) =
      (τ : ℂ) ^ n * (Complex.I * (q : ℂ)) ^ n *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iterDeriv_expLine]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Complex.real_smul]
  push_cast
  ring


lemma taylor_expLine (q τ : ℝ) (n : ℕ) :
    Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ)) =
      (∑ k ∈ Finset.range (n + 1),
        (Complex.I * (q : ℂ) * (τ : ℂ)) ^ k / (k.factorial : ℂ)) +
      (n.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (((1 - t) ^ n * τ ^ (n + 1) : ℝ) : ℂ) *
          ((Complex.I * (q : ℂ)) ^ (n + 1) *
            Complex.exp (Complex.I * (q : ℂ) * ((t * τ : ℝ) : ℂ))) := by
  have hreal : ContDiff ℝ (n + 1 : ℕ) (fun x : ℝ => (x : ℂ)) :=
    Complex.ofRealCLM.contDiff
  have hcont : ContDiff ℝ (n + 1 : ℕ)
      (fun x : ℝ => Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) :=
    (contDiff_const.mul hreal).cexp
  have H := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := fun x : ℝ => Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
    (x := (0 : ℝ)) (y := τ) (n := n)
    (fun t ht => hcont.contDiffAt)
  simp only [zero_add, zero_smul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at H
  rw [H]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [iterF_expLine]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [Complex.real_smul]
    push_cast
    ring
  · congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    simp only [smul_eq_mul]
    rw [iterF_expLine]
    rw [Complex.real_smul]
    push_cast
    ring

lemma norm_expLine (q x : ℝ) : ‖Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma expLine_taylor_bound (q τ : ℝ) (n : ℕ) (hτ : 0 ≤ τ) :
    ‖Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ)) -
      (∑ k ∈ Finset.range (n + 1),
        (Complex.I * (q : ℂ) * (τ : ℂ)) ^ k / (k.factorial : ℂ))‖ ≤
      |q * τ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hweight : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = (1 / (n + 1 : ℝ)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n)]
    simp [integral_pow]
  have hbound : ‖∫ t in (0 : ℝ)..1,
        (((1 - t) ^ n * τ ^ (n + 1) : ℝ) : ℂ) *
          ((Complex.I * (q : ℂ)) ^ (n + 1) *
            Complex.exp (Complex.I * (q : ℂ) * ((t * τ : ℝ) : ℂ)))‖ ≤
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ n * τ ^ (n + 1)) * |q| ^ (n + 1) := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · filter_upwards [] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have hsub : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      simp only [Complex.norm_mul, Complex.norm_pow, Complex.norm_real, Complex.norm_I,
        one_mul, Real.norm_eq_abs]
      rw [norm_expLine, mul_one, abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ n * τ ^ (n + 1))]
    · apply Continuous.intervalIntegrable
      fun_prop
  have heq : Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ)) -
      (∑ k ∈ Finset.range (n + 1),
        (Complex.I * (q : ℂ) * (τ : ℂ)) ^ k / (k.factorial : ℂ)) =
      (n.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (((1 - t) ^ n * τ ^ (n + 1) : ℝ) : ℂ) *
          ((Complex.I * (q : ℂ)) ^ (n + 1) *
            Complex.exp (Complex.I * (q : ℂ) * ((t * τ : ℝ) : ℂ))) := by
    rw [taylor_expLine]
    abel
  have hfac : ‖(n.factorial : ℝ)⁻¹‖ = (n.factorial : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [heq, norm_smul, hfac]
  calc
    (n.factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
        (((1 - t) ^ n * τ ^ (n + 1) : ℝ) : ℂ) *
          ((Complex.I * (q : ℂ)) ^ (n + 1) *
            Complex.exp (Complex.I * (q : ℂ) * ((t * τ : ℝ) : ℂ)))‖
      ≤ (n.factorial : ℝ)⁻¹ *
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ n * τ ^ (n + 1)) * |q| ^ (n + 1) := by
          gcongr
    _ = |q * τ| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
        hweight, abs_mul, abs_of_nonneg hτ, Nat.factorial_succ]
      push_cast
      field_simp
      ring

/- Audited component: Infrastructure.lean -/

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval BigOperators

namespace HighOrderDD

/-- A measurable real function bounded by one on `[0,1]` is interval integrable. -/
lemma intervalIntegrable_of_measurable_of_abs_le_one {y : ℝ → ℝ}
    (hy : Measurable y) (hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1) :
    IntervalIntegrable y volume 0 1 := by
  have hi : IntegrableOn y (Set.Icc (0 : ℝ) 1) := by
    apply IntegrableOn.of_bound (by simp) hy.aestronglyMeasurable.restrict 1
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [Real.norm_eq_abs] using hy1 t ht
  apply IntegrableOn.intervalIntegrable
  simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hi

/-- The same boundedness hypothesis gives integrability after coercion to `ℂ`. -/
lemma intervalIntegrable_complex_ofReal_of_measurable_of_abs_le_one {y : ℝ → ℝ}
    (hy : Measurable y) (hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1) :
    IntervalIntegrable (fun t => (y t : ℂ)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  exact Integrable.ofReal
    ((intervalIntegrable_iff_integrableOn_Icc_of_le
      (show (0 : ℝ) ≤ 1 by norm_num)).1
      (intervalIntegrable_of_measurable_of_abs_le_one hy hy1))

/-- Integrability of a complex monomial weighted by `y`. -/
lemma intervalIntegrable_complex_momentIntegrand {y : ℝ → ℝ}
    (hy : Measurable y) (hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1) (m : ℕ) :
    IntervalIntegrable (fun t => (y t : ℂ) * (t : ℂ) ^ m) volume 0 1 := by
  exact (intervalIntegrable_complex_ofReal_of_measurable_of_abs_le_one hy hy1).mul_continuousOn
    (by fun_prop)

/-- Integrability of the full Fourier integrand in `controlAmp`. -/
lemma intervalIntegrable_controlIntegrand {y : ℝ → ℝ}
    (hy : Measurable y) (hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1) (ω T : ℝ) :
    IntervalIntegrable
      (fun t => (y t : ℂ) * Complex.exp (Complex.I * ω * T * t)) volume 0 1 := by
  exact (intervalIntegrable_complex_ofReal_of_measurable_of_abs_le_one hy hy1).mul_continuousOn
    (by fun_prop)

/-- A vanished real moment also vanishes after coercion to a complex interval integral. -/
lemma integral_complex_monomial_eq_zero {K : ℕ} {y : ℝ → ℝ} {m : ℕ}
    (hm : ∀ n < K, moment y n = 0) (hmK : m < K) :
    (∫ t in (0 : ℝ)..1, (y t : ℂ) * (t : ℂ) ^ m) = 0 := by
  have heq : (fun t : ℝ => (y t : ℂ) * (t : ℂ) ^ m) =
      (fun t : ℝ => ((y t * t ^ m : ℝ) : ℂ)) := by
    funext t
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [heq, intervalIntegral.integral_ofReal]
  change ((moment y m : ℝ) : ℂ) = 0
  rw [hm m hmK, Complex.ofReal_zero]

/-- All terms of degree below `K` integrate to zero against `y`, with arbitrary complex
coefficients. -/
lemma integral_mul_complex_taylorPolynomial_eq_zero {K : ℕ} {y : ℝ → ℝ}
    (hy : Measurable y) (hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1)
    (hm : ∀ m < K, moment y m = 0) (a : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, (y t : ℂ) *
      ∑ m ∈ Finset.range K, a m * (t : ℂ) ^ m) = 0 := by
  calc
    (∫ t in (0 : ℝ)..1, (y t : ℂ) *
        ∑ m ∈ Finset.range K, a m * (t : ℂ) ^ m) =
        ∫ t in (0 : ℝ)..1, ∑ m ∈ Finset.range K,
          a m * ((y t : ℂ) * (t : ℂ) ^ m) := by
      congr 1
      funext t
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ = ∑ m ∈ Finset.range K,
        ∫ t in (0 : ℝ)..1, a m * ((y t : ℂ) * (t : ℂ) ^ m) := by
      rw [intervalIntegral.integral_finset_sum]
      intro m hm
      exact (intervalIntegrable_complex_momentIntegrand hy hy1 m).const_mul (a m)
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro m hmrange
      rw [intervalIntegral.integral_const_mul,
        integral_complex_monomial_eq_zero hm (Finset.mem_range.1 hmrange), mul_zero]

/-- On the normalized interval, the Fourier integrand has norm at most one. -/
lemma norm_controlIntegrand_le_one {y : ℝ → ℝ}
    (hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1) (ω T : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(y t : ℂ) * Complex.exp (Complex.I * ω * T * t)‖ ≤ 1 := by
  have hexp : Complex.I * (ω : ℂ) * (T : ℂ) * (t : ℂ) =
      Complex.I * ((ω * T * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_mul, hexp, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real]
  exact hy1 t ht

end HighOrderDD

/- Audited component: Outer.lean -/

set_option autoImplicit false

open Nat

/-- The quadratic filter bound follows from the two linear-amplitude bounds. -/
lemma filter_bound_of_controlAmp_bounds
    (K : ℕ) (yα yβ : ℝ → ℝ) (ω T : ℝ)
    (hα : ‖HighOrderDD.controlAmp yα ω T‖ ≤ T * |ω * T| ^ K / (K + 1)!)
    (hβ : ‖HighOrderDD.controlAmp yβ ω T‖ ≤ T * |ω * T| ^ K / (K + 1)!) :
    ‖HighOrderDD.filterFn yα yβ ω T‖ ≤
      T ^ 2 * |ω * T| ^ (2 * K) / ((K + 1)! : ℝ) ^ 2 := by
  have hB : 0 ≤ T * |ω * T| ^ K / (K + 1)! :=
    le_trans (norm_nonneg _) hα
  calc
    ‖HighOrderDD.filterFn yα yβ ω T‖ =
        ‖HighOrderDD.controlAmp yα ω T‖ * ‖HighOrderDD.controlAmp yβ ω T‖ := by
      simp [HighOrderDD.filterFn]
    _ ≤ (T * |ω * T| ^ K / (K + 1)!) * (T * |ω * T| ^ K / (K + 1)!) :=
      mul_le_mul hα hβ (norm_nonneg _) hB
    _ = T ^ 2 * |ω * T| ^ (2 * K) / ((K + 1)! : ℝ) ^ 2 := by
      rw [two_mul K, pow_add]
      ring

/-- Assemble all three conclusions from a single-function control-amplitude estimate. -/
lemma eq_S40_of_controlAmp_bound
    (hcontrol : ∀ (K : ℕ) (y : ℝ → ℝ), Measurable y →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1) →
      (∀ m < K, HighOrderDD.moment y m = 0) →
      ∀ ω T : ℝ, 0 ≤ T →
        ‖HighOrderDD.controlAmp y ω T‖ ≤ T * |ω * T| ^ K / (K + 1)!)
    (K : ℕ) (yα yβ : ℝ → ℝ) (hα : Measurable yα) (hβ : Measurable yβ)
    (hα1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |yα t| ≤ 1)
    (hβ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |yβ t| ≤ 1)
    (hmα : ∀ m < K, HighOrderDD.moment yα m = 0)
    (hmβ : ∀ m < K, HighOrderDD.moment yβ m = 0) :
    ∀ ω T : ℝ, 0 ≤ T →
      ‖HighOrderDD.controlAmp yα ω T‖ ≤ T * |ω * T| ^ K / (K + 1)! ∧
      ‖HighOrderDD.controlAmp yβ ω T‖ ≤ T * |ω * T| ^ K / (K + 1)! ∧
      ‖HighOrderDD.filterFn yα yβ ω T‖ ≤
        T ^ 2 * |ω * T| ^ (2 * K) / ((K + 1)! : ℝ) ^ 2 := by
  intro ω T hT
  have hα' := hcontrol K yα hα hα1 hmα ω T hT
  have hβ' := hcontrol K yβ hβ hβ1 hmβ ω T hT
  exact ⟨hα', hβ', filter_bound_of_controlAmp_bounds K yα yβ ω T hα' hβ'⟩

#print axioms filter_bound_of_controlAmp_bounds
#print axioms eq_S40_of_controlAmp_bound

/- Audited component: ControlAdapter.lean -/

set_option autoImplicit false

open MeasureTheory Set
open Nat
open scoped BigOperators Interval

lemma control_scaled_bound (K : ℕ) (y : ℝ → ℝ) (hy : Measurable y)
    (hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1)
    (hm : ∀ m < K, HighOrderDD.moment y m = 0) (q T : ℝ) (hT : 0 ≤ T) :
    ‖(T : ℂ) * ∫ τ in (0 : ℝ)..1,
      (y τ : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ))‖ ≤
      T * |q| ^ K / (K + 1)! := by
  by_cases hK : K = 0
  · subst K
    have hJ : ‖∫ τ in (0 : ℝ)..1,
        (y τ : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ))‖ ≤ 1 := by
      calc
        _ ≤ ∫ _τ in (0 : ℝ)..1, (1 : ℝ) := by
          apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          · filter_upwards [] with τ hτ
            have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hτ
            rw [norm_mul, norm_expLine, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact hy1 τ hτ'
          · exact intervalIntegrable_const
        _ = 1 := by simp
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT] using
      mul_le_mul_of_nonneg_left hJ hT
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    let n := K - 1
    have hn : n + 1 = K := Nat.sub_add_cancel hKpos
    let a : ℕ → ℂ := fun k => (Complex.I * (q : ℂ)) ^ k / (k.factorial : ℂ)
    let P : ℝ → ℂ := fun τ => ∑ k ∈ Finset.range K, a k * (τ : ℂ) ^ k
    have hPzero : (∫ τ in (0 : ℝ)..1, (y τ : ℂ) * P τ) = 0 := by
      exact HighOrderDD.integral_mul_complex_taylorPolynomial_eq_zero hy hy1 hm a
    have hF : IntervalIntegrable (fun τ : ℝ => (y τ : ℂ) *
        Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ))) volume 0 1 := by
      exact (HighOrderDD.intervalIntegrable_complex_ofReal_of_measurable_of_abs_le_one
        hy hy1).mul_continuousOn (by fun_prop)
    have hPint : IntervalIntegrable (fun τ : ℝ => (y τ : ℂ) * P τ) volume 0 1 := by
      exact (HighOrderDD.intervalIntegrable_complex_ofReal_of_measurable_of_abs_le_one
        hy hy1).mul_continuousOn (by fun_prop)
    have hPform (τ : ℝ) : P τ = ∑ k ∈ Finset.range K,
        (Complex.I * (q : ℂ) * (τ : ℂ)) ^ k / (k.factorial : ℂ) := by
      dsimp [P, a]
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_pow]
      ring
    have hJeq : (∫ τ in (0 : ℝ)..1, (y τ : ℂ) *
        Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ))) =
        ∫ τ in (0 : ℝ)..1, (y τ : ℂ) *
          (Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ)) - P τ) := by
      calc
        _ = (∫ τ in (0 : ℝ)..1, (y τ : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ))) -
            ∫ τ in (0 : ℝ)..1, (y τ : ℂ) * P τ := by rw [hPzero, sub_zero]
        _ = ∫ τ in (0 : ℝ)..1, ((y τ : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ)) - (y τ : ℂ) * P τ) :=
          (intervalIntegral.integral_sub hF hPint).symm
        _ = _ := by
          apply intervalIntegral.integral_congr
          intro τ hτ
          ring
    have hJbound : ‖∫ τ in (0 : ℝ)..1, (y τ : ℂ) *
        (Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ)) - P τ)‖ ≤
        ∫ τ in (0 : ℝ)..1, |q| ^ K * τ ^ K / (K ! : ℝ) := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · filter_upwards [] with τ hτ
        have hτ0 : 0 ≤ τ := hτ.1.le
        have hrem := expLine_taylor_bound q τ n hτ0
        rw [hn] at hrem
        rw [← hPform τ] at hrem
        calc
          ‖(y τ : ℂ) * (Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ)) - P τ)‖ =
              ‖(y τ : ℂ)‖ * ‖Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ)) - P τ‖ :=
            norm_mul _ _
          _ ≤ 1 * (|q * τ| ^ K / (K ! : ℝ)) := by
            apply mul_le_mul
            · simpa only [Complex.norm_real, Real.norm_eq_abs] using
                hy1 τ (Set.Ioc_subset_Icc_self hτ)
            · exact hrem
            · exact norm_nonneg _
            · exact zero_le_one
          _ = |q| ^ K * τ ^ K / (K ! : ℝ) := by
            rw [abs_mul, abs_of_nonneg hτ0, mul_pow]
            ring
      · apply Continuous.intervalIntegrable
        fun_prop
    have hInt : (∫ τ in (0 : ℝ)..1, |q| ^ K * τ ^ K / (K ! : ℝ)) =
        |q| ^ K / ((K + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
      simp only [integral_pow, sub_zero, zero_pow (Nat.succ_ne_zero K), one_pow,
        Nat.cast_add, Nat.cast_one, zero_div]
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    have hJ : ‖∫ τ in (0 : ℝ)..1, (y τ : ℂ) *
        Complex.exp (Complex.I * (q : ℂ) * (τ : ℂ))‖ ≤
        |q| ^ K / ((K + 1).factorial : ℝ) := by
      rw [hJeq]
      exact hJbound.trans_eq hInt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left (by simpa using hJ) hT

lemma controlAmp_bound_audit (K : ℕ) (y : ℝ → ℝ) (hy : Measurable y)
    (hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |y t| ≤ 1)
    (hm : ∀ m < K, HighOrderDD.moment y m = 0) :
    ∀ ω T : ℝ, 0 ≤ T →
      ‖HighOrderDD.controlAmp y ω T‖ ≤ T * |ω * T| ^ K / (K + 1)! := by
  intro ω T hT
  have h := control_scaled_bound K y hy hy1 hm (ω * T) T hT
  have hInt : (∫ τ in (0 : ℝ)..1, (y τ : ℂ) *
      Complex.exp (Complex.I * ω * T * τ)) =
      ∫ τ in (0 : ℝ)..1, (y τ : ℂ) *
      Complex.exp (Complex.I * ((ω * T : ℝ) : ℂ) * τ) := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    dsimp only
    have he : Complex.I * (ω : ℂ) * (T : ℂ) * (τ : ℂ) =
        Complex.I * ((ω * T : ℝ) : ℂ) * (τ : ℂ) := by
      push_cast
      ring
    rw [he]
  rw [HighOrderDD.controlAmp, hInt]
  exact h

#print axioms control_scaled_bound
#print axioms controlAmp_bound_audit

theorem solution (K : ℕ) (yα yβ : ℝ → ℝ) (hα : Measurable yα) (hβ : Measurable yβ)
    (hα1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |yα t| ≤ 1) (hβ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |yβ t| ≤ 1)
    (hmα : ∀ m < K, HighOrderDD.moment yα m = 0) (hmβ : ∀ m < K, HighOrderDD.moment yβ m = 0) :
    ∀ ω T : ℝ, 0 ≤ T →
      ‖HighOrderDD.controlAmp yα ω T‖ ≤ T * |ω * T| ^ K / (K + 1)! ∧
      ‖HighOrderDD.controlAmp yβ ω T‖ ≤ T * |ω * T| ^ K / (K + 1)! ∧
      ‖HighOrderDD.filterFn yα yβ ω T‖ ≤ T ^ 2 * |ω * T| ^ (2 * K) / ((K + 1)! : ℝ) ^ 2 := by
  exact eq_S40_of_controlAmp_bound controlAmp_bound_audit K yα yβ hα hβ hα1 hβ1 hmα hmβ

#print axioms solution
