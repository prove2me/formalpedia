-- Prove2me | solution 1 for Helfgott.integral_log_sq_etaSq_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T10:43:57.347043+00:00
-- url     : https://prove2.me/submissions/2525f5c3-58cc-4487-849d-eaaa9b76df97

import Mathlib
import Definitions.hex_61.hex_8b.Def_Helfgott_etaSq
open Real MeasureTheory Set Filter
open scoped Real
open Helfgott

theorem integral_rpow_exp_sq {q : ℝ} (hq : -1 < q) :
    ∫ v in Ioi (0:ℝ), v ^ q * Real.exp (-v ^ (2:ℝ)) = (1 / 2) * Real.Gamma ((q + 1) / 2) :=
  integral_rpow_mul_exp_neg_rpow (by norm_num) hq

theorem Gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * √π := by
  have h1 : Real.Gamma (3 / 2) = 1 / 2 * √π := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h1]; ring

theorem etaSq_eq {v : ℝ} (_hv : 0 < v) : etaSq v = v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)) := by
  have h1 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  have h2 : Real.exp (-v ^ 2 / 2) ^ 2 = Real.exp (-v ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [etaSq, mul_pow, h1, h2, Real.rpow_two, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem log_sq_le (v : ℝ) (hv : 0 < v) : Real.log v ^ 2 ≤ v + v⁻¹ - 2 := by
  set t := Real.log v with ht
  have hv' : v = Real.exp t := (Real.exp_log hv).symm
  have hvi : v⁻¹ = Real.exp (-t) := by rw [hv', Real.exp_neg]
  have hs : Real.exp t + Real.exp (-t) - 2 = 4 * Real.sinh (t / 2) ^ 2 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp t = Real.exp (t / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [h1, h2]; nlinarith [h3]
  have hsq : (t / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 := by
    rcases le_total 0 t with h | h
    · have := Real.self_le_sinh_iff.2 (by linarith : 0 ≤ t / 2)
      exact pow_le_pow_left₀ (by linarith) this 2
    · have := Real.sinh_le_self_iff.2 (by linarith : t / 2 ≤ 0)
      nlinarith
  rw [hvi]; nth_rewrite 1 [hv']
  nlinarith

/-- `∫₀^∞ (log v)² η(v)² dv ≤ 3/2 − 3√π/4`. -/
theorem solution :
    ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaSq v ≤ 3 / 2 - 3 * √π / 4 := by
  have i5 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 5) (by norm_num) (by norm_num)
  have i3 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 3) (by norm_num) (by norm_num)
  have i4 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 4) (by norm_num) (by norm_num)
  set R : ℝ → ℝ := fun v => v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ)) + v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ)) -
    2 * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ))) with hR
  have iR : IntegrableOn R (Ioi 0) := (i5.add i3).sub (i4.const_mul 2)
  have hpt : ∀ v ∈ Ioi (0:ℝ), Real.log v ^ 2 * etaSq v ≤ R v := by
    intro v (hv : 0 < v)
    rw [etaSq_eq hv]
    have h := log_sq_le v hv
    have e : R v = (v + v⁻¹ - 2) * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ))) := by
      simp only [hR]
      have h5 : v ^ (5:ℝ) = v * v ^ (4:ℝ) := by
        rw [show (5:ℝ) = 1 + 4 by norm_num, Real.rpow_add hv, Real.rpow_one]
      have h3 : v ^ (3:ℝ) = v⁻¹ * v ^ (4:ℝ) := by
        rw [show (4:ℝ) = 1 + 3 by norm_num, Real.rpow_add hv, Real.rpow_one, ← mul_assoc,
          inv_mul_cancel₀ hv.ne', one_mul]
      rw [h5, h3]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have iL : IntegrableOn (fun v => Real.log v ^ 2 * etaSq v) (Ioi 0) := by
    refine iR.mono' (by unfold etaSq; fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold etaSq; positivity)]
    exact hpt v hv
  refine (setIntegral_mono_on iL iR measurableSet_Ioi hpt).trans (le_of_eq ?_)
  have hs : ∫ v in Ioi (0:ℝ), R v = (∫ v in Ioi (0:ℝ), v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ))) +
      (∫ v in Ioi (0:ℝ), v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ))) -
        2 * ∫ v in Ioi (0:ℝ), v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)) := by
    have j1 : IntegrableOn (fun v : ℝ => v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ)) +
        v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ))) (Ioi 0) := i5.add i3
    have j2 : IntegrableOn (fun v : ℝ => 2 * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)))) (Ioi 0) :=
      i4.const_mul 2
    rw [← integral_add i5 i3, ← integral_const_mul, ← integral_sub j1 j2]
  rw [hs, integral_rpow_exp_sq (by norm_num), integral_rpow_exp_sq (by norm_num),
    integral_rpow_exp_sq (by norm_num)]
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3:ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; norm_num
  rw [show ((5:ℝ) + 1) / 2 = 3 by norm_num, show ((3:ℝ) + 1) / 2 = 2 by norm_num,
    show ((4:ℝ) + 1) / 2 = 5 / 2 by norm_num, g3, Real.Gamma_two, Gamma_five_halves]
  ring
