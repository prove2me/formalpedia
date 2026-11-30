-- Prove2me | solution 1 for FoundationsML.MultiClass.binomial_entropy_factor_quadratic_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:50:28.268462+00:00
-- url     : https://prove2.me/submissions/f7ffb65d-532e-4a09-9363-49f11c3a6ab1

import Mathlib

open Real

theorem solution :
    (∀ x : ℝ, |x| < 1 → Real.exp (x ^ 2) ≤ (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x)) ∧
    (∀ x : ℝ, |x| ≤ 1 / Real.sqrt 2 → (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x) ≤ Real.exp (2 * x ^ 2)) := by
  -- series of `g x = (1-x) log (1-x) + (1+x) log (1+x)`
  have hser : ∀ x : ℝ, |x| < 1 →
      HasSum (fun k : ℕ => x ^ (2 * k + 2) / ((2 * k + 1) * (k + 1)))
        ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) := by
    intro x hx
    have h1 := Real.hasSum_log_sub_log_of_abs_lt_one hx
    have hx2 : |x ^ 2| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)
    have h2 := Real.hasSum_pow_div_log_of_abs_lt_one hx2
    have h3 := (h1.mul_left x).sub h2
    have hpos1 : 0 < 1 - x := by linarith [neg_abs_le x, le_abs_self x]
    have hpos2 : 0 < 1 + x := by linarith [neg_abs_le x, le_abs_self x]
    have hlog : Real.log (1 - x ^ 2) = Real.log (1 - x) + Real.log (1 + x) := by
      rw [← Real.log_mul hpos1.ne' hpos2.ne']; ring_nf
    have ef : (fun k : ℕ => x ^ (2 * k + 2) / ((2 * k + 1) * (k + 1))) =
        fun b : ℕ => x * (2 * (1 / (2 * (b : ℝ) + 1)) * x ^ (2 * b + 1)) - (x ^ 2) ^ (b + 1) / (b + 1) := by
      funext k
      have hk1 : (0 : ℝ) < 2 * k + 1 := by positivity
      have hk2 : (0 : ℝ) < k + 1 := by positivity
      rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
      field_simp
      ring
    have ea : (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) =
        x * (Real.log (1 + x) - Real.log (1 - x)) - -Real.log (1 - x ^ 2) := by
      rw [hlog]; ring
    rw [ef, ea]; exact h3
  have hexp : ∀ x : ℝ, |x| < 1 →
      (1 - x) ^ (1 - x) * (1 + x) ^ (1 + x) =
        Real.exp ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) := by
    intro x hx
    have hpos1 : 0 < 1 - x := by linarith [neg_abs_le x, le_abs_self x]
    have hpos2 : 0 < 1 + x := by linarith [neg_abs_le x, le_abs_self x]
    rw [Real.rpow_def_of_pos hpos1, Real.rpow_def_of_pos hpos2, ← Real.exp_add]
    ring_nf
  have hterm_nonneg : ∀ x : ℝ, ∀ k : ℕ, 0 ≤ x ^ (2 * k + 2) / ((2 * k + 1) * (k + 1)) := by
    intro x k
    apply div_nonneg _ (by positivity)
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; positivity
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [hexp x hx]
    apply Real.exp_le_exp.2
    have := le_hasSum (hser x hx) 0 (fun j _ => hterm_nonneg x j)
    simpa using this
  · have hsq : x ^ 2 ≤ 1 / 2 := by
      have h0 : 0 ≤ |x| := abs_nonneg x
      have : |x| ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ h0 hx 2
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at this
      linarith
    have hx1 : |x| < 1 := by
      have : 1 / Real.sqrt 2 < 1 := by
        rw [div_lt_one (by positivity)]
        have : (1 : ℝ) < Real.sqrt 2 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      linarith
    rw [hexp x hx1]
    apply Real.exp_le_exp.2
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hlt : x ^ 2 < 1 := by linarith
    have hgeo := (hasSum_geometric_of_lt_one hx2 hlt).mul_left (x ^ 2)
    have hle : ∀ k : ℕ, x ^ (2 * k + 2) / ((2 * k + 1) * (k + 1)) ≤ x ^ 2 * (x ^ 2) ^ k := by
      intro k
      have e : x ^ 2 * (x ^ 2) ^ k = x ^ (2 * k + 2) := by
        rw [← pow_mul, ← pow_add]; ring_nf
      rw [e]
      apply div_le_self (by rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; positivity)
      have : (1 : ℝ) ≤ 2 * k + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have := hasSum_le hle (hser x hx1) hgeo
    have h1x : 0 < 1 - x ^ 2 := by linarith
    calc (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) ≤ x ^ 2 * (1 - x ^ 2)⁻¹ := this
      _ ≤ 2 * x ^ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ h1x]
        nlinarith
