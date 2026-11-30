-- Prove2me | solution 1 for Complex.integral_norm_betaKernel_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:16.98632+00:00
-- url     : https://prove2.me/submissions/9e1133a0-54a4-4623-a689-798b4bcc6d13

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral

set_option autoImplicit true
@[expose] public section
open MeasureTheory
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution (u v : ℂ) {a : ℝ} (ha : 0 < a) :
    ∫ t in (0 : ℝ)..a, ‖(t : ℂ) ^ (u - 1) * ((a : ℂ) - t) ^ (v - 1)‖ =
      a ^ (u.re + v.re - 1) *
        ∫ t in (0 : ℝ)..1, ‖(t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)‖ := by
  have hchg :=
    intervalIntegral.smul_integral_comp_mul_left
      (f := fun t : ℝ => ‖(t : ℂ) ^ (u - 1) * ((a : ℂ) - t) ^ (v - 1)‖)
      (a := 0) (b := 1) a
  simp only [mul_zero, mul_one] at hchg
  rw [← hchg, smul_eq_mul]
  simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [← integral_const_mul, ← integral_const_mul]
  rw [setIntegral_congr_set (μ := volume) Ioo_ae_eq_Ioc.symm,
    setIntegral_congr_set (μ := volume) Ioo_ae_eq_Ioc.symm]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hpos : 0 < a * t := mul_pos ha ht0
  have hpos' : 0 < a * (1 - t) := mul_pos ha (sub_pos.mpr ht1)
  have h1 : ‖((a * t : ℝ) : ℂ) ^ (u - 1)‖ = a ^ (u.re - 1) * t ^ (u.re - 1) := by
    rw [norm_cpow_eq_rpow_re_of_pos hpos, Real.mul_rpow ha.le ht0.le, sub_re, one_re]
  have h2 : ‖((a : ℂ) - (a * t : ℝ)) ^ (v - 1)‖ =
      a ^ (v.re - 1) * (1 - t) ^ (v.re - 1) := by
    have h : (a : ℂ) - (a * t : ℝ) = ((a * (1 - t) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h, norm_cpow_eq_rpow_re_of_pos hpos', Real.mul_rpow ha.le (sub_nonneg.mpr ht1.le),
      sub_re, one_re]
  have h3 : ‖(t : ℂ) ^ (u - 1) * (1 - (t : ℂ)) ^ (v - 1)‖ =
      t ^ (u.re - 1) * (1 - t) ^ (v.re - 1) := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re,
      show (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht1), sub_re, one_re]
  have hrpow : a * a ^ (u.re - 1) * a ^ (v.re - 1) = a ^ (u.re + v.re - 1) := by
    have h1 : a * a ^ (u.re - 1) = a ^ u.re := by
      rw [mul_comm, ← Real.rpow_add_one ha.ne', sub_add_cancel]
    rw [h1, ← Real.rpow_add ha]
    ring_nf
  rw [norm_mul, h1, h2, h3]
  calc
    a * (a ^ (u.re - 1) * t ^ (u.re - 1) *
        (a ^ (v.re - 1) * (1 - t) ^ (v.re - 1))) =
        (a * a ^ (u.re - 1) * a ^ (v.re - 1)) *
          (t ^ (u.re - 1) * (1 - t) ^ (v.re - 1)) := by ring
    _ = a ^ (u.re + v.re - 1) *
        (t ^ (u.re - 1) * (1 - t) ^ (v.re - 1)) := by rw [hrpow]
end Complex
