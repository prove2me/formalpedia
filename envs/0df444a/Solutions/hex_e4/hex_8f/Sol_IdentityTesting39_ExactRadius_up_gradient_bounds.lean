-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.up_gradient_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:45:17.179885+00:00
-- url     : https://prove2.me/submissions/899fe736-e33b-4b56-8ff6-b13660707a8f

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open IdentityTesting39.ExactRadius

theorem solution (q r w : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hw : 0 ≤ w) :
    -3 ≤ meanGradient q r ∧ meanGradient q r ≤ 1 ∧
    q * (meanGradient q r)^2 ≤ 9 * triangularCost q r ∧
    triangularCost q r ≤ meanGradient q r * (r - q) ∧
    0 ≤ quadraticGradient q w ∧ quadraticGradient q w ≤ 1 ∧
    q^2 * (quadraticGradient q w)^2 ≤ 4 * collisionCost q w ∧
    collisionCost q w ≤ quadraticGradient q w * w ∧
    0 ≤ triangularCost q r ∧ 0 ≤ collisionCost q w := by
  unfold meanGradient quadraticGradient triangularCost collisionCost
  rcases eq_or_lt_of_le hq with h0 | hqp
  · subst h0
    simp only [if_true, add_zero, sub_zero]
    have hT : r ^ 2 / r = r := by
      rcases eq_or_lt_of_le hr with h | h
      · subst h; simp
      · field_simp
    have hP : w ^ 2 / ((0:ℝ) ^ 2 + w) = w := by
      rcases eq_or_lt_of_le hw with h | h
      · subst h; simp
      · rw [zero_pow two_ne_zero, zero_add]; field_simp
    rw [hT, hP]
    refine ⟨by norm_num, le_rfl, by simp; exact hr, by simp, by norm_num, le_rfl, by simp; exact hw,
      by simp, hr, hw⟩
  · have hq0 : q ≠ 0 := hqp.ne'
    simp only [hq0, if_false]
    have hs : 0 < r + q := by linarith
    have ht : 0 < q^2 + w := by positivity
    have key1 : 4 * q^2 / (r+q)^2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hpos1 : 0 ≤ 4 * q^2 / (r+q)^2 := by positivity
    have ha : 1 - 4 * q ^ 2 / (r + q) ^ 2 = (r - q) * (r + 3*q) / (r+q)^2 := by
      field_simp; ring
    have hb0 : 0 ≤ w * (2 * q ^ 2 + w) / (q ^ 2 + w) ^ 2 := by positivity
    refine ⟨by linarith, by linarith, ?_, ?_, hb0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha, div_pow, mul_pow, mul_div_assoc', mul_div_assoc',
        div_le_div_iff₀ (by positivity) hs]
      have h1 : q * (r + 3*q)^2 ≤ 9 * (r+q)^3 := by
        have : (r + 3*q)^2 ≤ 9 * (r+q)^2 := by nlinarith
        have : q ≤ r + q := by linarith
        nlinarith [sq_nonneg (r+q)]
      have h2 : 0 ≤ (r-q)^2 := sq_nonneg _
      have e : q * ((r - q) ^ 2 * (r + 3 * q) ^ 2) * (r + q) =
          ((r-q)^2 * (r+q)) * (q * (r + 3*q)^2) := by ring
      have e2 : 9 * (r - q) ^ 2 * ((r + q) ^ 2) ^ 2 = ((r-q)^2 * (r+q)) * (9 * (r+q)^3) := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · rw [ha, div_mul_eq_mul_div, div_le_div_iff₀ hs (by positivity)]
      have : (r - q)^2 * (r+q)^2 * (r+q) ≤ (r-q)^2 * (r+q)^2 * (r + 3*q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    · rw [div_le_one (by positivity)]; nlinarith
    · rw [div_pow, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) ht]
      have h1 : q^2 * (2*q^2 + w)^2 ≤ 4 * (q^2+w)^3 := by
        have : (2*q^2 + w)^2 ≤ 4 * (q^2+w)^2 := by nlinarith
        have : q^2 ≤ q^2 + w := by linarith
        nlinarith [sq_nonneg (q^2+w)]
      have e : q ^ 2 * (w * (2 * q ^ 2 + w)) ^ 2 * (q ^ 2 + w) =
          (w^2 * (q^2+w)) * (q^2 * (2*q^2+w)^2) := by ring
      have e2 : 4 * w ^ 2 * ((q ^ 2 + w) ^ 2) ^ 2 = (w^2 * (q^2+w)) * (4 * (q^2+w)^3) := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ ht (by positivity)]
      have : w^2 * (q^2+w)^2 * (q^2+w) ≤ w^2 * (q^2+w)^2 * (2*q^2+w) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    · positivity
    · positivity
