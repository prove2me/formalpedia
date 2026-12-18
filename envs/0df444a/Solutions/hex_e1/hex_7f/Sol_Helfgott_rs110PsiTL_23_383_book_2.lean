-- Prove2me | solution 2 for Helfgott.rs110PsiTL_23_383_book
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T07:43:46.052758+00:00
-- url     : https://prove2.me/submissions/0cd7532a-a4ec-4820-a9d9-ea4cb8592472

import Theorems.hex_84.hex_ef.Thm_TaoFivePrimes_dusart_table1_psi_bound_row_23_20261114
import Theorems.hex_c1.hex_e0.Thm_TaoFivePrimes_dusart_theta_error_log_four

namespace RS110Clean

open Real

lemma log4_lt : Real.log 4 < 13863 / 10000 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith [Real.log_two_lt_d9]

lemma exp_ge (n : ℕ) (b : ℝ) (hb : b ≤ (2.7182818283 : ℝ) ^ n) :
    b ≤ Real.exp n := by
  have h1 : (2.7182818283 : ℝ) ^ n ≤ Real.exp 1 ^ n :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  rw [← Real.exp_one_rpow, Real.rpow_natCast]; linarith

/-- `0 ≤ ψ x - θ x ≤ 6 √x` once `x ≥ 20^6`. -/
lemma psi_sub_theta (x : ℝ) (hx : (64000000 : ℝ) ≤ x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x ≤ 6 * Real.sqrt x := by
  refine ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), ?_⟩
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hx1 : (1:ℝ) ≤ x := by linarith
  set t := x ^ ((6:ℝ)⁻¹) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx0 _
  have ht6 : t ^ (6:ℕ) = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have ht20 : (20:ℝ) ≤ t := by
    by_contra h
    push Not at h
    have : t ^ (6:ℕ) < 20 ^ (6:ℕ) := pow_lt_pow_left₀ h ht0 (by norm_num)
    norm_num at this; linarith
  have e2 : x ^ ((2:ℝ)⁻¹) = t ^ (3:ℕ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have e3 : x ^ ((3:ℝ)⁻¹) = t ^ (2:ℕ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have e5 : x ^ ((5:ℝ)⁻¹) ≤ x ^ ((3:ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hs : Real.sqrt x = t ^ (3:ℕ) := by rw [Real.sqrt_eq_rpow, ← e2]; norm_num
  have c := log4_lt
  have p2 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((2:ℝ)⁻¹))
  have p3 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((3:ℝ)⁻¹))
  have p5 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((5:ℝ)⁻¹))
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have p5' : (Real.log 4 + 4) * x ^ ((5:ℝ)⁻¹) ≤ (Real.log 4 + 4) * x ^ ((3:ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_left e5 (by linarith)
  have hm := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [e2] at p2 hm
  rw [e3] at p3 p5' hm
  rw [hs]
  have key : (Real.log 4 + 4) * (t ^ 3 + 2 * t ^ 2) ≤ 6 * t ^ 3 := by
    have h1 : (Real.log 4 + 4) * (t ^ 3 + 2 * t ^ 2) ≤ (13863/10000 + 4) * (t ^ 3 + 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [sq_nonneg t, mul_nonneg (mul_nonneg ht0 ht0) (sub_nonneg.mpr ht20)]
  nlinarith

end RS110Clean

open RS110Clean in
theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 23 ≤ x → x ≤ Real.exp 38.3 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro _ x hx hxu
  have e23 : (9700000000 : ℝ) ≤ Real.exp 23 := by
    have := exp_ge 23 9700000000 (by norm_num); exact_mod_cast this
  have hxl : (9700000000 : ℝ) ≤ x := le_trans e23 hx
  have hx0 : (0:ℝ) < x := by linarith
  have hL23 : (23:ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hLu : Real.log x ≤ 38.3 := (Real.log_le_iff_le_exp hx0).mpr hxu
  have hL0 : 0 < Real.log x := by linarith
  set L := Real.log x with hL
  set s := Real.sqrt x with hsdef
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg x
  have hsl : ∀ b : ℝ, 0 ≤ b → b ^ 2 ≤ x → b ≤ s := fun b hb hbx =>
    Real.le_sqrt_of_sq_le hbx
  obtain ⟨D0, D6⟩ := psi_sub_theta x (by linarith)
  have hth : Chebyshev.theta x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) :=
    Chebyshev.theta_eq_sum_primesLE x
  have hT := TaoFivePrimes.dusart_theta_error_log_four x (by linarith)
  rw [← hth] at hT
  have hP := TaoFivePrimes.dusart_table1_psi_bound_row_23_20261114 x hx
  rw [lt_div_iff₀ hL0, lt_div_iff₀ hL0]
  -- abs bounds via ψ - θ
  have aT : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [abs_le] at *; constructor <;> linarith [le_abs_self (Chebyshev.psi x - x), neg_abs_le (Chebyshev.psi x - x)]
  have aP : |Chebyshev.psi x - x| ≤ |Chebyshev.theta x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
    rw [abs_le] at *; constructor <;> linarith [le_abs_self (Chebyshev.theta x - x), neg_abs_le (Chebyshev.theta x - x)]
  rcases le_or_gt L 25 with h25 | h25
  · -- 23 ≤ L ≤ 25: Dusart row 23
    have hs98 : (98000:ℝ) ≤ s := hsl _ (by norm_num) (by linarith)
    have hTb : |Chebyshev.theta x - x| ≤ 2431/10000000 * x + 6 * s := by linarith
    constructor
    · nlinarith [abs_nonneg (Chebyshev.psi x - x)]
    · nlinarith [abs_nonneg (Chebyshev.theta x - x)]
  rcases le_or_gt L 28 with h28 | h28
  · -- 25 < L ≤ 28
    have e25 : (70000000000 : ℝ) ≤ x := by
      have h := exp_ge 25 70000000000 (by norm_num)
      have : Real.exp 25 ≤ x := by
        rw [← Real.exp_log hx0]; exact Real.exp_le_exp.mpr h25.le
      push_cast at h; linarith
    have hs : (260000:ℝ) ≤ s := hsl _ (by norm_num) (by linarith)
    have hTb : |Chebyshev.theta x - x| ≤ 2431/10000000 * x + 6 * s := by linarith
    constructor
    · nlinarith [abs_nonneg (Chebyshev.psi x - x)]
    · nlinarith [abs_nonneg (Chebyshev.theta x - x)]
  · -- 28 < L ≤ 38.3: θ log⁴ bound
    have e28 : (1000000000000 : ℝ) ≤ x := by
      have h := exp_ge 28 1000000000000 (by norm_num)
      have : Real.exp 28 ≤ x := by
        rw [← Real.exp_log hx0]; exact Real.exp_le_exp.mpr h28.le
      push_cast at h; linarith
    have hs : (1000000:ℝ) ≤ s := hsl _ (by norm_num) (by linarith)
    have hL3 : (21952:ℝ) ≤ L ^ 3 := by nlinarith [mul_pos hL0 hL0]
    have hq : (1513/10:ℝ) * x / L ^ 4 * L ≤ (1513/10) / 21952 * x := by
      rw [div_mul_eq_mul_div, show L ^ 4 = L ^ 3 * L by ring, mul_div_mul_right _ _ hL0.ne']
      rw [div_le_iff₀ (by positivity)]
      have : (1513/10:ℝ) / 21952 * x * L ^ 3 ≥ (1513/10) / 21952 * x * 21952 :=
        mul_le_mul_of_nonneg_left hL3 (by positivity)
      linarith
    have hTL : |Chebyshev.theta x - x| * L ≤ (1513/10) / 21952 * x :=
      le_trans (mul_le_mul_of_nonneg_right hT hL0.le) hq
    constructor
    · have : |Chebyshev.psi x - x| * L ≤ |Chebyshev.theta x - x| * L + 6 * s * L := by
        nlinarith
      nlinarith
    · nlinarith
