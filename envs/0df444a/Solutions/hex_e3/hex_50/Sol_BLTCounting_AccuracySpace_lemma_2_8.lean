-- Prove2me | solution 1 for BLTCounting.AccuracySpace.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:35.166544+00:00
-- url     : https://prove2.me/submissions/a4cf2a19-29d5-43ea-b3ec-a9ffb85ebc44

import Mathlib

open Complex MeasureTheory

namespace BLT28

/-- the logistic substitution -/
noncomputable def sig (t : ℝ) : ℝ := (1 + Real.exp (-2 * t))⁻¹

lemma sig_deriv (t : ℝ) :
    HasDerivAt sig (-(Real.exp (-2 * t) * (-2)) / (1 + Real.exp (-2 * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-2 * y)) (Real.exp (-2 * t) * (-2)) t := by
    have := ((hasDerivAt_id t).const_mul (-2)).exp
    simpa using this.const_add 1
  exact h1.inv (by positivity)

lemma sig_inj : Set.InjOn sig Set.univ := by
  intro x _ y _ hxy
  unfold sig at hxy
  have h := inv_injective hxy
  have h2 : Real.exp (-2 * x) = Real.exp (-2 * y) := by linarith
  have := Real.exp_injective h2
  linarith

lemma sig_image : sig '' Set.univ = Set.Ioo 0 1 := by
  ext x
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ioo]
  constructor
  · rintro ⟨t, rfl⟩
    unfold sig
    have hE := Real.exp_pos (-2 * t)
    refine ⟨by positivity, ?_⟩
    rw [inv_lt_one₀ (by positivity)]
    linarith
  · rintro ⟨h0, h1⟩
    refine ⟨-(1/2) * Real.log ((1 - x) / x), ?_⟩
    unfold sig
    have hpos : 0 < (1 - x) / x := div_pos (by linarith) h0
    have : -2 * (-(1/2) * Real.log ((1 - x) / x)) = Real.log ((1 - x) / x) := by ring
    rw [this, Real.exp_log hpos]
    field_simp
    ring

lemma cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (y : ℂ) :
    (x : ℂ) ^ y = cexp ((Real.log x : ℂ) * y) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ofReal_log hx.le]

lemma pointwise (a ξ t : ℝ) :
    |(-(Real.exp (-2 * t) * (-2)) / (1 + Real.exp (-2 * t)) ^ 2)| •
        (((sig t : ℝ) : ℂ) ^ (((a : ℂ) - I * ξ) / 2 - 1) *
          (1 - ((sig t : ℝ) : ℂ)) ^ (((a : ℂ) + I * ξ) / 2 - 1)) =
      (((2 : ℝ) ^ (1 - a) : ℝ) : ℂ) *
        (((Real.cosh t ^ (-a) : ℝ) : ℂ) * cexp (-(I * ξ * t))) := by
  set E := Real.exp (-2 * t) with hE
  set D := 1 + E with hD
  have hEp : 0 < E := Real.exp_pos _
  have hDp : 0 < D := by rw [hD]; linarith
  have hsig : sig t = D⁻¹ := rfl
  have h1s : (1 : ℂ) - ((sig t : ℝ) : ℂ) = (((E / D) : ℝ) : ℂ) := by
    have hne : ((1 : ℂ) + (E : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + E ≠ 0)
    rw [hsig, hD]; push_cast
    field_simp
    ring
  have habs : |(-(E * (-2)) / D ^ 2)| = Real.exp (Real.log 2 + (-2 * t) - 2 * Real.log D) := by
    rw [abs_of_pos (div_pos (by nlinarith) (by positivity))]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num), ← hE,
      show 2 * Real.log D = Real.log (D ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
    ring
  have hlogE : Real.log E = -2 * t := by rw [hE, Real.log_exp]
  have hcosh : Real.cosh t = Real.exp t * D / 2 := by
    rw [Real.cosh_eq, hD, hE, mul_add, ← Real.exp_add]
    ring_nf
  have hcoshpos : 0 < Real.cosh t := Real.cosh_pos t
  have hlogcosh : Real.log (Real.cosh t) = t + Real.log D - Real.log 2 := by
    rw [hcosh, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) hDp.ne',
      Real.log_exp]
  have hrc : Real.cosh t ^ (-a) = Real.exp (-a * (t + Real.log D - Real.log 2)) := by
    rw [Real.rpow_def_of_pos hcoshpos, hlogcosh]; ring_nf
  have h2 : (2 : ℝ) ^ (1 - a) = Real.exp ((1 - a) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [habs, h1s, hsig, cpow_ofReal_pos (inv_pos.mpr hDp), cpow_ofReal_pos (div_pos hEp hDp),
    hrc, h2, Real.log_inv, Real.log_div hEp.ne' hDp.ne', hlogE]
  rw [Complex.real_smul]
  push_cast
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem main (a ξ : ℝ) (ha : 0 < a) :
    ∫ t : ℝ, ((Real.cosh t ^ (-a) : ℝ) : ℂ) * cexp (-(I * ξ * t)) =
      (((2 : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ) *
        Complex.Gamma (((a : ℂ) + I * ξ) / 2) * Complex.Gamma (((a : ℂ) - I * ξ) / 2) := by
  set p : ℂ := ((a : ℂ) - I * ξ) / 2 with hp
  set q : ℂ := ((a : ℂ) + I * ξ) / 2 with hq
  have hpre : 0 < p.re := by rw [hp]; simp; linarith
  have hqre : 0 < q.re := by rw [hq]; simp; linarith
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hpre hqre
  have hpq : p + q = (a : ℂ) := by rw [hp, hq]; ring
  rw [hpq, Complex.Gamma_ofReal] at hG
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  -- beta integral as a substitution
  have hB : Complex.betaIntegral p q =
      (((2 : ℝ) ^ (1 - a) : ℝ) : ℂ) *
        ∫ t : ℝ, ((Real.cosh t ^ (-a) : ℝ) : ℂ) * cexp (-(I * ξ * t)) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← sig_image,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun t _ => (sig_deriv t).hasDerivWithinAt) sig_inj, Measure.restrict_univ,
      ← integral_const_mul]
    congr 1
    funext t
    rw [hp, hq]
    exact pointwise a ξ t
  have h2 : (((2 : ℝ) ^ (a - 1) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 - a) : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.rpow_add (by norm_num)]; simp
  calc ∫ t : ℝ, ((Real.cosh t ^ (-a) : ℝ) : ℂ) * cexp (-(I * ξ * t))
      = (((2 : ℝ) ^ (a - 1) : ℝ) : ℂ) * Complex.betaIntegral p q := by
        rw [hB, ← mul_assoc, h2, one_mul]
    _ = _ := by
        have hGc : ((Real.Gamma a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGa
        rw [mul_assoc, mul_comm (Complex.Gamma q), hG]
        push_cast
        field_simp

end BLT28

theorem solution (a ξ : ℝ) (ha : 0 < a) :
    ∫ t : ℝ, ((Real.cosh t ^ (-a) : ℝ) : ℂ) * cexp (-(I * ξ * t)) =
      (((2 : ℝ) ^ (a - 1) / Real.Gamma a : ℝ) : ℂ) *
        Complex.Gamma (((a : ℂ) + I * ξ) / 2) * Complex.Gamma (((a : ℂ) - I * ξ) / 2) :=
  BLT28.main a ξ ha
