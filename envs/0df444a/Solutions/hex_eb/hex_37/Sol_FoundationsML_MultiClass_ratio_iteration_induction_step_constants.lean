-- Prove2me | solution 1 for FoundationsML.MultiClass.ratio_iteration_induction_step_constants
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:41:41.305347+00:00
-- url     : https://prove2.me/submissions/23e082a1-6b79-4f72-b7f0-4bf05b6b2e97

import Mathlib

open Real

theorem solution (C c ε : ℝ) (hC1 : 1 < C) (hc : 0 ≤ c) (hcC : 4 * c ≤ C) (hε0 : 0 < ε)
    (hεC : ε ≤ (C ^ 4)⁻¹) (r : ℕ → ℝ) (hr0 : r 0 = 1)
    (hr : ∀ k, r (k + 1) = min (C * Real.sqrt (r k * ε)) 1) :
    (∀ k, ε ≤ r k) ∧ (∀ k, r (k + 1) = C * Real.sqrt (r k * ε)) ∧
    (∀ k, c * (ε + Real.sqrt (r k * ε)) ≤ r (k + 1) / 2) ∧
    (∀ k, r (k + 1) / 2 + c * Real.sqrt (r k * ε) ≤ r (k + 1)) := by
  have hCpos : 0 < C := by linarith
  set q : ℝ := C * Real.sqrt ε with hq
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hq0 : 0 < q := mul_pos hCpos hsε
  -- `√ε ≤ C⁻²`, hence `q ≤ C⁻¹ < 1`
  have hsle : Real.sqrt ε ≤ (C ^ 2)⁻¹ := by
    rw [show (C ^ 2)⁻¹ = Real.sqrt ((C ^ 4)⁻¹) by
      rw [Real.sqrt_inv, show C ^ 4 = (C ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hεC
  have hqC : q ≤ C⁻¹ := by
    rw [hq]; calc C * Real.sqrt ε ≤ C * (C ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsle hCpos.le
      _ = C⁻¹ := by field_simp
  have hq1 : q < 1 := lt_of_le_of_lt hqC (inv_lt_one_of_one_lt₀ hC1)
  have hε1 : ε < 1 := by
    have : (C ^ 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hC1 (by norm_num))
    linarith
  -- part 1: closed form
  have h1 : ∀ k : ℕ, r k = q ^ (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) := by
    intro k
    induction k with
    | zero => rw [hr0]; simp
    | succ k ih =>
      rw [hr k, ih]
      have hs : Real.sqrt (q ^ (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) * ε) =
          q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]
        congr 2; ring
      rw [hs]
      have he : C * (q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε) =
          q ^ (2 * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) := by
        rw [show C * (q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * Real.sqrt ε) = q ^ (1 - ((2 : ℝ) ^ k)⁻¹) * q by
          rw [hq]; ring, ← Real.rpow_add_one hq0.ne']
        congr 1; rw [pow_succ]; field_simp; ring
      rw [he]
      apply min_eq_left
      apply Real.rpow_le_one hq0.le hq1.le
      have : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
  -- lower bound r_k ≥ ε
  have hlow : ∀ k, ε ≤ r k := by
    intro k
    rcases k with _ | k
    · rw [hr0]; linarith
    · rw [h1]
      have hle : q ^ (2 : ℝ) ≤ q ^ (2 * (1 - ((2 : ℝ) ^ (k + 1))⁻¹)) := by
        apply Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le
        have : 0 ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
        linarith
      refine le_trans ?_ hle
      rw [Real.rpow_two, hq, mul_pow, Real.sq_sqrt hε0.le]
      have h1C : 1 ≤ C ^ 2 := one_le_pow₀ hC1.le
      nlinarith
  have hstep : ∀ k, r (k + 1) = C * Real.sqrt (r k * ε) := by
    intro k
    rw [hr k]
    apply min_eq_left
    have hrk1 : r k ≤ 1 := by
      rw [h1]; apply Real.rpow_le_one hq0.le hq1.le
      have : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      linarith
    have hrk0 : 0 ≤ r k := le_trans hε0.le (hlow k)
    calc C * Real.sqrt (r k * ε) ≤ C * Real.sqrt ε := by
          gcongr; nlinarith
      _ = q := by rw [hq]
      _ ≤ 1 := hq1.le
  have hεs : ∀ k, ε ≤ Real.sqrt (r k * ε) := by
    intro k
    calc ε = Real.sqrt (ε * ε) := (Real.sqrt_mul_self hε0.le).symm
      _ ≤ Real.sqrt (r k * ε) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hlow k) hε0.le)
  refine ⟨hlow, hstep, fun k => ?_, fun k => ?_⟩
  · rw [hstep]
    have h0 := hεs k
    have h2 : 0 ≤ Real.sqrt (r k * ε) := Real.sqrt_nonneg _
    nlinarith
  · rw [hstep]
    have h2 : 0 ≤ Real.sqrt (r k * ε) := Real.sqrt_nonneg _
    nlinarith
