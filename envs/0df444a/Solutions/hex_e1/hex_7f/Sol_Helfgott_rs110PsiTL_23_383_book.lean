-- Prove2me | solution 1 for Helfgott.rs110PsiTL_23_383_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T13:09:51.138388+00:00
-- url     : https://prove2.me/submissions/e68ab39a-e819-4bf2-9275-c2ed0ce41f56

import Mathlib
import Theorems.hex_33.hex_6b.Thm_BroughanRH_schoenfeldPsi

open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 0

namespace RS110Ge1300Proof

theorem log_four_add_four_lt : Real.log 4 + 4 < (5.4 : ℝ) := by
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)
    norm_num at h
    linarith
  rw [hlog]
  linarith [Real.log_two_lt_d9]

theorem cube_root_le {x : ℝ} (hx : 100000 ≤ x) : x ^ ((3 : ℝ)⁻¹) ≤ 0.15 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have h6 : (20 / 3 : ℝ) ≤ x ^ ((6 : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num : (0 : ℝ) ≤ 20 / 3) hx0.le
      (by norm_num : (0 : ℝ) < 6)).2
    calc
      (20 / 3 : ℝ) ^ (6 : ℝ) ≤ 100000 := by norm_num [Real.rpow_natCast]
      _ ≤ x := hx
  have h := mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hx0.le ((3 : ℝ)⁻¹))
  rw [← Real.rpow_add hx0] at h
  rw [show (6 : ℝ)⁻¹ + (3 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow] at h
  nlinarith

theorem fifth_root_le {x : ℝ} (hx : 100000 ≤ x) : x ^ ((5 : ℝ)⁻¹) ≤ 0.04 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hbase : (25 : ℝ) ^ (10 : ℕ) ≤ x ^ (3 : ℕ) := by
    calc
      (25 : ℝ) ^ (10 : ℕ) ≤ (100000 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ x ^ (3 : ℕ) := by gcongr
  have h10 : (25 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num) (Real.rpow_nonneg hx0.le (3 / 10 : ℝ))
      (by norm_num : (0 : ℝ) < 10)).mp
    rw [← Real.rpow_mul hx0.le]
    rw [show (3 / 10 : ℝ) * 10 = 3 by norm_num]
    simpa only [Real.rpow_ofNat] using hbase
  have h := mul_le_mul_of_nonneg_right h10 (Real.rpow_nonneg hx0.le ((5 : ℝ)⁻¹))
  rw [← Real.rpow_add hx0] at h
  rw [show (3 / 10 : ℝ) + (5 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow] at h
  nlinarith

theorem psi_sub_theta_le {x : ℝ} (hx : 100000 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 6.5 * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have h2 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((2 : ℝ)⁻¹))
  have h3 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((3 : ℝ)⁻¹))
  have h5 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg hx0 ((5 : ℝ)⁻¹))
  have h2' : Chebyshev.psi (x ^ ((2 : ℝ)⁻¹)) ≤ 5.4 * Real.sqrt x := by
    calc
      _ ≤ (Real.log 4 + 4) * x ^ ((2 : ℝ)⁻¹) := h2
      _ ≤ 5.4 * x ^ ((2 : ℝ)⁻¹) := mul_le_mul_of_nonneg_right log_four_add_four_lt.le (by positivity)
      _ = 5.4 * Real.sqrt x := by rw [Real.sqrt_eq_rpow]; norm_num
  have h3' : Chebyshev.psi (x ^ ((3 : ℝ)⁻¹)) ≤ 5.4 * (0.15 * Real.sqrt x) := by
    calc
      _ ≤ (Real.log 4 + 4) * x ^ ((3 : ℝ)⁻¹) := h3
      _ ≤ 5.4 * x ^ ((3 : ℝ)⁻¹) := mul_le_mul_of_nonneg_right log_four_add_four_lt.le (by positivity)
      _ ≤ 5.4 * (0.15 * Real.sqrt x) := mul_le_mul_of_nonneg_left (cube_root_le hx) (by norm_num)
  have h5' : Chebyshev.psi (x ^ ((5 : ℝ)⁻¹)) ≤ 5.4 * (0.04 * Real.sqrt x) := by
    calc
      _ ≤ (Real.log 4 + 4) * x ^ ((5 : ℝ)⁻¹) := h5
      _ ≤ 5.4 * x ^ ((5 : ℝ)⁻¹) := mul_le_mul_of_nonneg_right log_four_add_four_lt.le (by positivity)
      _ ≤ 5.4 * (0.04 * Real.sqrt x) := mul_le_mul_of_nonneg_left (fifth_root_le hx) (by norm_num)
  have h := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  nlinarith [Real.sqrt_nonneg x]

end RS110Ge1300Proof

open RS110Ge1300Proof

theorem solution :
    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2) →
      ∀ x : ℝ, Real.exp 23 ≤ x → x ≤ Real.exp 38.3 →
        |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
          |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
  intro hRH x hx hxupper
  have hxp : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog_pos : 0 < Real.log x := by
    have h := (Real.le_log_iff_exp_le hxp).mpr hx
    linarith
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have hp23 : (2.7182818283 : ℝ) ^ 23 ≤ (Real.exp 1) ^ 23 := pow_le_pow_left₀ (by norm_num) he1 23
  have hexp23_pow : Real.exp 23 = (Real.exp 1) ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp23_big : (9000000000 : ℝ) ≤ Real.exp 23 := by
    rw [hexp23_pow]
    calc (9000000000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 23 := by norm_num
      _ ≤ (Real.exp 1) ^ 23 := hp23
  have hx73 : (73.2 : ℝ) ≤ x := by
    have hexp_lo : Real.exp 23 ≤ Real.exp (23 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hx5 : (100000 : ℝ) ≤ x := by
    have hexp_lo : Real.exp 23 ≤ Real.exp (23 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hpsi_b := BroughanRH.schoenfeldPsi x hx73
  have hterr : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + 6.5 * Real.sqrt x := by
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le (Chebyshev.psi x - x), psi_sub_theta_le hx5, Chebyshev.theta_le_psi x]
    · nlinarith [le_abs_self (Chebyshev.psi x - x), Chebyshev.theta_le_psi x, Real.sqrt_nonneg x]
  have hxlo_1 : Real.exp (23 : ℝ) ≤ x := hx
  rcases le_or_gt x (Real.exp 23.4) with hxhi_1 | hxgt_1
  ·
    have hsqrt_ge_1 : (97000 : ℝ) ≤ Real.sqrt x := by
      have hexp1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
      have hpown : (2.7182818283 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 :=
        pow_le_pow_left₀ (by norm_num) hexp1 11
      have hquad : (1 + (0.5 : ℝ) + (0.5 : ℝ)^2 / 2) ≤ Real.exp (0.5 : ℝ) :=
        Real.quadratic_le_exp_of_nonneg (by norm_num)
      have hhalf : Real.exp (11.5 : ℝ) = (Real.exp 1) ^ 11 * Real.exp (0.5 : ℝ) := by
        rw [show (11.5 : ℝ) = (11 : ℝ) + (0.5 : ℝ) by norm_num, Real.exp_add]
        congr 1
        rw [← Real.exp_nat_mul]
        norm_num
      have hBhalf : (97000 : ℝ) ≤ Real.exp (11.5 : ℝ) := by
        rw [hhalf]
        calc
          (97000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 11 * (1 + (0.5 : ℝ) + (0.5 : ℝ)^2 / 2) := by norm_num
          _ ≤ (Real.exp 1) ^ 11 * Real.exp (0.5 : ℝ) :=
            mul_le_mul hpown hquad (by positivity) (by positivity)
      have hexplo : (97000 : ℝ) ^ 2 ≤ Real.exp (23 : ℝ) := by
        have hsplit : Real.exp (23 : ℝ) = Real.exp (11.5 : ℝ) * Real.exp (11.5 : ℝ) := by
          rw [← Real.exp_add]
          congr 1
          norm_num
        rw [hsplit]
        nlinarith [hBhalf, Real.exp_pos (11.5 : ℝ)]
      rw [Real.le_sqrt (by norm_num) hxp.le]
      exact hexplo.trans hxlo_1
    have hlog_le_1 : Real.log x ≤ (23.4 : ℝ) :=
      (Real.log_le_iff_le_exp hxp).mpr hxhi_1
    have hnum_1 : (Real.log x) ^ 3 + 208 * Real.log x ≤
        (0.0077629 * 24 : ℝ) * (97000 : ℝ) := by
      have h1 : (Real.log x) ^ 3 ≤ (23.4 : ℝ) ^ 3 := by gcongr
      have h2 : 208 * Real.log x ≤ 208 * (23.4 : ℝ) := by gcongr
      have h3 : (23.4 : ℝ) ^ 3 + 208 * (23.4 : ℝ) ≤
          (0.0077629 * 24 : ℝ) * (97000 : ℝ) := by norm_num
      nlinarith
    have hnum := hnum_1
    have hsqrt_ge := hsqrt_ge_1
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxp.le
    have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h8pi_pos : 0 < 8 * Real.pi := by nlinarith [hpi3]
    have hpi_ne : (8 * Real.pi : ℝ) ≠ 0 := ne_of_gt h8pi_pos
    have hcore_psi : (Real.log x) ^ 3 < (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
      nlinarith [hnum, hlog_pos, hsqrt_nonneg, hpi3]
    have hcore_theta : (Real.log x) ^ 3 + 52 * Real.pi * Real.log x <
        (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
      nlinarith [hnum, hlog_pos, hpi3, hpi4]
    -- psi_mid: sqrt x L^2 /(8 pi) < c x / L ; field_simp -> sqrt x L^3 < c*8pi*x
    have hpsi_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) <
        0.0077629 * x / Real.log x := by
      field_simp [hpi_ne, hlog_pos.ne']
      nlinarith [hcore_psi, hsqrt_sq, hsqrt_nonneg]
    have hpsi : |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x :=
      lt_trans hpsi_b hpsi_mid
    -- theta_mid: (sqrt x L^2 /(8pi) + 6.5 sqrt x) < c x / L
    have htheta_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x <
        0.0077629 * x / Real.log x := by
      field_simp [hpi_ne, hlog_pos.ne']
      nlinarith [hcore_theta, hsqrt_sq, hsqrt_nonneg]
    have htheta : |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
      have hadd : |Chebyshev.psi x - x| + 6.5 * Real.sqrt x <
          Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x := by
        nlinarith [hpsi_b]
      exact lt_of_le_of_lt hterr (lt_trans hadd htheta_mid)
    exact ⟨hpsi, htheta⟩

  ·
    have hxlo_2 : Real.exp (23.4 : ℝ) ≤ x := le_of_lt hxgt_1
    rcases le_or_gt x (Real.exp 23.8) with hxhi_2 | hxgt_2
    ·
      have hsqrt_ge_2 : (116000 : ℝ) ≤ Real.sqrt x := by
        have hexp1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
        have hpown : (2.7182818283 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 :=
          pow_le_pow_left₀ (by norm_num) hexp1 11
        have hquad : (1 + (0.7 : ℝ) + (0.7 : ℝ)^2 / 2) ≤ Real.exp (0.7 : ℝ) :=
          Real.quadratic_le_exp_of_nonneg (by norm_num)
        have hhalf : Real.exp (11.7 : ℝ) = (Real.exp 1) ^ 11 * Real.exp (0.7 : ℝ) := by
          rw [show (11.7 : ℝ) = (11 : ℝ) + (0.7 : ℝ) by norm_num, Real.exp_add]
          congr 1
          rw [← Real.exp_nat_mul]
          norm_num
        have hBhalf : (116000 : ℝ) ≤ Real.exp (11.7 : ℝ) := by
          rw [hhalf]
          calc
            (116000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 11 * (1 + (0.7 : ℝ) + (0.7 : ℝ)^2 / 2) := by norm_num
            _ ≤ (Real.exp 1) ^ 11 * Real.exp (0.7 : ℝ) :=
              mul_le_mul hpown hquad (by positivity) (by positivity)
        have hexplo : (116000 : ℝ) ^ 2 ≤ Real.exp (23.4 : ℝ) := by
          have hsplit : Real.exp (23.4 : ℝ) = Real.exp (11.7 : ℝ) * Real.exp (11.7 : ℝ) := by
            rw [← Real.exp_add]
            congr 1
            norm_num
          rw [hsplit]
          nlinarith [hBhalf, Real.exp_pos (11.7 : ℝ)]
        rw [Real.le_sqrt (by norm_num) hxp.le]
        exact hexplo.trans hxlo_2
      have hlog_le_2 : Real.log x ≤ (23.8 : ℝ) :=
        (Real.log_le_iff_le_exp hxp).mpr hxhi_2
      have hnum_2 : (Real.log x) ^ 3 + 208 * Real.log x ≤
          (0.0077629 * 24 : ℝ) * (116000 : ℝ) := by
        have h1 : (Real.log x) ^ 3 ≤ (23.8 : ℝ) ^ 3 := by gcongr
        have h2 : 208 * Real.log x ≤ 208 * (23.8 : ℝ) := by gcongr
        have h3 : (23.8 : ℝ) ^ 3 + 208 * (23.8 : ℝ) ≤
            (0.0077629 * 24 : ℝ) * (116000 : ℝ) := by norm_num
        nlinarith
      have hnum := hnum_2
      have hsqrt_ge := hsqrt_ge_2
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxp.le
      have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have h8pi_pos : 0 < 8 * Real.pi := by nlinarith [hpi3]
      have hpi_ne : (8 * Real.pi : ℝ) ≠ 0 := ne_of_gt h8pi_pos
      have hcore_psi : (Real.log x) ^ 3 < (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
        nlinarith [hnum, hlog_pos, hsqrt_nonneg, hpi3]
      have hcore_theta : (Real.log x) ^ 3 + 52 * Real.pi * Real.log x <
          (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
        nlinarith [hnum, hlog_pos, hpi3, hpi4]
      -- psi_mid: sqrt x L^2 /(8 pi) < c x / L ; field_simp -> sqrt x L^3 < c*8pi*x
      have hpsi_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) <
          0.0077629 * x / Real.log x := by
        field_simp [hpi_ne, hlog_pos.ne']
        nlinarith [hcore_psi, hsqrt_sq, hsqrt_nonneg]
      have hpsi : |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x :=
        lt_trans hpsi_b hpsi_mid
      -- theta_mid: (sqrt x L^2 /(8pi) + 6.5 sqrt x) < c x / L
      have htheta_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x <
          0.0077629 * x / Real.log x := by
        field_simp [hpi_ne, hlog_pos.ne']
        nlinarith [hcore_theta, hsqrt_sq, hsqrt_nonneg]
      have htheta : |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
        have hadd : |Chebyshev.psi x - x| + 6.5 * Real.sqrt x <
            Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x := by
          nlinarith [hpsi_b]
        exact lt_of_le_of_lt hterr (lt_trans hadd htheta_mid)
      exact ⟨hpsi, htheta⟩

    ·
      have hxlo_3 : Real.exp (23.8 : ℝ) ≤ x := le_of_lt hxgt_2
      rcases le_or_gt x (Real.exp 24.6) with hxhi_3 | hxgt_3
      ·
        have hsqrt_ge_3 : (138000 : ℝ) ≤ Real.sqrt x := by
          have hexp1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
          have hpown : (2.7182818283 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 :=
            pow_le_pow_left₀ (by norm_num) hexp1 11
          have hquad : (1 + (0.9 : ℝ) + (0.9 : ℝ)^2 / 2) ≤ Real.exp (0.9 : ℝ) :=
            Real.quadratic_le_exp_of_nonneg (by norm_num)
          have hhalf : Real.exp (11.9 : ℝ) = (Real.exp 1) ^ 11 * Real.exp (0.9 : ℝ) := by
            rw [show (11.9 : ℝ) = (11 : ℝ) + (0.9 : ℝ) by norm_num, Real.exp_add]
            congr 1
            rw [← Real.exp_nat_mul]
            norm_num
          have hBhalf : (138000 : ℝ) ≤ Real.exp (11.9 : ℝ) := by
            rw [hhalf]
            calc
              (138000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 11 * (1 + (0.9 : ℝ) + (0.9 : ℝ)^2 / 2) := by norm_num
              _ ≤ (Real.exp 1) ^ 11 * Real.exp (0.9 : ℝ) :=
                mul_le_mul hpown hquad (by positivity) (by positivity)
          have hexplo : (138000 : ℝ) ^ 2 ≤ Real.exp (23.8 : ℝ) := by
            have hsplit : Real.exp (23.8 : ℝ) = Real.exp (11.9 : ℝ) * Real.exp (11.9 : ℝ) := by
              rw [← Real.exp_add]
              congr 1
              norm_num
            rw [hsplit]
            nlinarith [hBhalf, Real.exp_pos (11.9 : ℝ)]
          rw [Real.le_sqrt (by norm_num) hxp.le]
          exact hexplo.trans hxlo_3
        have hlog_le_3 : Real.log x ≤ (24.6 : ℝ) :=
          (Real.log_le_iff_le_exp hxp).mpr hxhi_3
        have hnum_3 : (Real.log x) ^ 3 + 208 * Real.log x ≤
            (0.0077629 * 24 : ℝ) * (138000 : ℝ) := by
          have h1 : (Real.log x) ^ 3 ≤ (24.6 : ℝ) ^ 3 := by gcongr
          have h2 : 208 * Real.log x ≤ 208 * (24.6 : ℝ) := by gcongr
          have h3 : (24.6 : ℝ) ^ 3 + 208 * (24.6 : ℝ) ≤
              (0.0077629 * 24 : ℝ) * (138000 : ℝ) := by norm_num
          nlinarith
        have hnum := hnum_3
        have hsqrt_ge := hsqrt_ge_3
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxp.le
        have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
        have h8pi_pos : 0 < 8 * Real.pi := by nlinarith [hpi3]
        have hpi_ne : (8 * Real.pi : ℝ) ≠ 0 := ne_of_gt h8pi_pos
        have hcore_psi : (Real.log x) ^ 3 < (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
          nlinarith [hnum, hlog_pos, hsqrt_nonneg, hpi3]
        have hcore_theta : (Real.log x) ^ 3 + 52 * Real.pi * Real.log x <
            (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
          nlinarith [hnum, hlog_pos, hpi3, hpi4]
        -- psi_mid: sqrt x L^2 /(8 pi) < c x / L ; field_simp -> sqrt x L^3 < c*8pi*x
        have hpsi_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) <
            0.0077629 * x / Real.log x := by
          field_simp [hpi_ne, hlog_pos.ne']
          nlinarith [hcore_psi, hsqrt_sq, hsqrt_nonneg]
        have hpsi : |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x :=
          lt_trans hpsi_b hpsi_mid
        -- theta_mid: (sqrt x L^2 /(8pi) + 6.5 sqrt x) < c x / L
        have htheta_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x <
            0.0077629 * x / Real.log x := by
          field_simp [hpi_ne, hlog_pos.ne']
          nlinarith [hcore_theta, hsqrt_sq, hsqrt_nonneg]
        have htheta : |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
          have hadd : |Chebyshev.psi x - x| + 6.5 * Real.sqrt x <
              Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x := by
            nlinarith [hpsi_b]
          exact lt_of_le_of_lt hterr (lt_trans hadd htheta_mid)
        exact ⟨hpsi, htheta⟩

      ·
        have hxlo_4 : Real.exp (24.6 : ℝ) ≤ x := le_of_lt hxgt_3
        rcases le_or_gt x (Real.exp 26.5) with hxhi_4 | hxgt_4
        ·
          have hsqrt_ge_4 : (218000 : ℝ) ≤ Real.sqrt x := by
            have hexp1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
            have hpown : (2.7182818283 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 :=
              pow_le_pow_left₀ (by norm_num) hexp1 12
            have hquad : (1 + (0.3 : ℝ) + (0.3 : ℝ)^2 / 2) ≤ Real.exp (0.3 : ℝ) :=
              Real.quadratic_le_exp_of_nonneg (by norm_num)
            have hhalf : Real.exp (12.3 : ℝ) = (Real.exp 1) ^ 12 * Real.exp (0.3 : ℝ) := by
              rw [show (12.3 : ℝ) = (12 : ℝ) + (0.3 : ℝ) by norm_num, Real.exp_add]
              congr 1
              rw [← Real.exp_nat_mul]
              norm_num
            have hBhalf : (218000 : ℝ) ≤ Real.exp (12.3 : ℝ) := by
              rw [hhalf]
              calc
                (218000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 12 * (1 + (0.3 : ℝ) + (0.3 : ℝ)^2 / 2) := by norm_num
                _ ≤ (Real.exp 1) ^ 12 * Real.exp (0.3 : ℝ) :=
                  mul_le_mul hpown hquad (by positivity) (by positivity)
            have hexplo : (218000 : ℝ) ^ 2 ≤ Real.exp (24.6 : ℝ) := by
              have hsplit : Real.exp (24.6 : ℝ) = Real.exp (12.3 : ℝ) * Real.exp (12.3 : ℝ) := by
                rw [← Real.exp_add]
                congr 1
                norm_num
              rw [hsplit]
              nlinarith [hBhalf, Real.exp_pos (12.3 : ℝ)]
            rw [Real.le_sqrt (by norm_num) hxp.le]
            exact hexplo.trans hxlo_4
          have hlog_le_4 : Real.log x ≤ (26.5 : ℝ) :=
            (Real.log_le_iff_le_exp hxp).mpr hxhi_4
          have hnum_4 : (Real.log x) ^ 3 + 208 * Real.log x ≤
              (0.0077629 * 24 : ℝ) * (218000 : ℝ) := by
            have h1 : (Real.log x) ^ 3 ≤ (26.5 : ℝ) ^ 3 := by gcongr
            have h2 : 208 * Real.log x ≤ 208 * (26.5 : ℝ) := by gcongr
            have h3 : (26.5 : ℝ) ^ 3 + 208 * (26.5 : ℝ) ≤
                (0.0077629 * 24 : ℝ) * (218000 : ℝ) := by norm_num
            nlinarith
          have hnum := hnum_4
          have hsqrt_ge := hsqrt_ge_4
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hpi4 : Real.pi < 4 := Real.pi_lt_four
          have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxp.le
          have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
          have h8pi_pos : 0 < 8 * Real.pi := by nlinarith [hpi3]
          have hpi_ne : (8 * Real.pi : ℝ) ≠ 0 := ne_of_gt h8pi_pos
          have hcore_psi : (Real.log x) ^ 3 < (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
            nlinarith [hnum, hlog_pos, hsqrt_nonneg, hpi3]
          have hcore_theta : (Real.log x) ^ 3 + 52 * Real.pi * Real.log x <
              (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
            nlinarith [hnum, hlog_pos, hpi3, hpi4]
          -- psi_mid: sqrt x L^2 /(8 pi) < c x / L ; field_simp -> sqrt x L^3 < c*8pi*x
          have hpsi_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) <
              0.0077629 * x / Real.log x := by
            field_simp [hpi_ne, hlog_pos.ne']
            nlinarith [hcore_psi, hsqrt_sq, hsqrt_nonneg]
          have hpsi : |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x :=
            lt_trans hpsi_b hpsi_mid
          -- theta_mid: (sqrt x L^2 /(8pi) + 6.5 sqrt x) < c x / L
          have htheta_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x <
              0.0077629 * x / Real.log x := by
            field_simp [hpi_ne, hlog_pos.ne']
            nlinarith [hcore_theta, hsqrt_sq, hsqrt_nonneg]
          have htheta : |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
            have hadd : |Chebyshev.psi x - x| + 6.5 * Real.sqrt x <
                Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x := by
              nlinarith [hpsi_b]
            exact lt_of_le_of_lt hterr (lt_trans hadd htheta_mid)
          exact ⟨hpsi, htheta⟩

        ·
          have hxlo_5 : Real.exp (26.5 : ℝ) ≤ x := le_of_lt hxgt_4
          rcases le_or_gt x (Real.exp 30) with hxhi_5 | hxgt_5
          ·
            have hsqrt_ge_5 : (566000 : ℝ) ≤ Real.sqrt x := by
              have hexp1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
              have hpown : (2.7182818283 : ℝ) ^ 13 ≤ (Real.exp 1) ^ 13 :=
                pow_le_pow_left₀ (by norm_num) hexp1 13
              have hquad : (1 + (0.25 : ℝ) + (0.25 : ℝ)^2 / 2) ≤ Real.exp (0.25 : ℝ) :=
                Real.quadratic_le_exp_of_nonneg (by norm_num)
              have hhalf : Real.exp (13.25 : ℝ) = (Real.exp 1) ^ 13 * Real.exp (0.25 : ℝ) := by
                rw [show (13.25 : ℝ) = (13 : ℝ) + (0.25 : ℝ) by norm_num, Real.exp_add]
                congr 1
                rw [← Real.exp_nat_mul]
                norm_num
              have hBhalf : (566000 : ℝ) ≤ Real.exp (13.25 : ℝ) := by
                rw [hhalf]
                calc
                  (566000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 13 * (1 + (0.25 : ℝ) + (0.25 : ℝ)^2 / 2) := by norm_num
                  _ ≤ (Real.exp 1) ^ 13 * Real.exp (0.25 : ℝ) :=
                    mul_le_mul hpown hquad (by positivity) (by positivity)
              have hexplo : (566000 : ℝ) ^ 2 ≤ Real.exp (26.5 : ℝ) := by
                have hsplit : Real.exp (26.5 : ℝ) = Real.exp (13.25 : ℝ) * Real.exp (13.25 : ℝ) := by
                  rw [← Real.exp_add]
                  congr 1
                  norm_num
                rw [hsplit]
                nlinarith [hBhalf, Real.exp_pos (13.25 : ℝ)]
              rw [Real.le_sqrt (by norm_num) hxp.le]
              exact hexplo.trans hxlo_5
            have hlog_le_5 : Real.log x ≤ (30 : ℝ) :=
              (Real.log_le_iff_le_exp hxp).mpr hxhi_5
            have hnum_5 : (Real.log x) ^ 3 + 208 * Real.log x ≤
                (0.0077629 * 24 : ℝ) * (566000 : ℝ) := by
              have h1 : (Real.log x) ^ 3 ≤ (30 : ℝ) ^ 3 := by gcongr
              have h2 : 208 * Real.log x ≤ 208 * (30 : ℝ) := by gcongr
              have h3 : (30 : ℝ) ^ 3 + 208 * (30 : ℝ) ≤
                  (0.0077629 * 24 : ℝ) * (566000 : ℝ) := by norm_num
              nlinarith
            have hnum := hnum_5
            have hsqrt_ge := hsqrt_ge_5
            have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have hpi4 : Real.pi < 4 := Real.pi_lt_four
            have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxp.le
            have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
            have h8pi_pos : 0 < 8 * Real.pi := by nlinarith [hpi3]
            have hpi_ne : (8 * Real.pi : ℝ) ≠ 0 := ne_of_gt h8pi_pos
            have hcore_psi : (Real.log x) ^ 3 < (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
              nlinarith [hnum, hlog_pos, hsqrt_nonneg, hpi3]
            have hcore_theta : (Real.log x) ^ 3 + 52 * Real.pi * Real.log x <
                (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
              nlinarith [hnum, hlog_pos, hpi3, hpi4]
            -- psi_mid: sqrt x L^2 /(8 pi) < c x / L ; field_simp -> sqrt x L^3 < c*8pi*x
            have hpsi_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) <
                0.0077629 * x / Real.log x := by
              field_simp [hpi_ne, hlog_pos.ne']
              nlinarith [hcore_psi, hsqrt_sq, hsqrt_nonneg]
            have hpsi : |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x :=
              lt_trans hpsi_b hpsi_mid
            -- theta_mid: (sqrt x L^2 /(8pi) + 6.5 sqrt x) < c x / L
            have htheta_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x <
                0.0077629 * x / Real.log x := by
              field_simp [hpi_ne, hlog_pos.ne']
              nlinarith [hcore_theta, hsqrt_sq, hsqrt_nonneg]
            have htheta : |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
              have hadd : |Chebyshev.psi x - x| + 6.5 * Real.sqrt x <
                  Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x := by
                nlinarith [hpsi_b]
              exact lt_of_le_of_lt hterr (lt_trans hadd htheta_mid)
            exact ⟨hpsi, htheta⟩

          ·
            have hxlo_6 : Real.exp (30 : ℝ) ≤ x := le_of_lt hxgt_5
            have hsqrt_ge_6 : (3260000 : ℝ) ≤ Real.sqrt x := by
              have hexp1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
              have hpown : (2.7182818283 : ℝ) ^ 15 ≤ (Real.exp 1) ^ 15 :=
                pow_le_pow_left₀ (by norm_num) hexp1 15
              have hquad : (1 + (0 : ℝ) + (0 : ℝ)^2 / 2) ≤ Real.exp (0 : ℝ) :=
                Real.quadratic_le_exp_of_nonneg (by norm_num)
              have hhalf : Real.exp (15 : ℝ) = (Real.exp 1) ^ 15 * Real.exp (0 : ℝ) := by
                rw [show (15 : ℝ) = (15 : ℝ) + (0 : ℝ) by norm_num, Real.exp_add]
                congr 1
                rw [← Real.exp_nat_mul]
                norm_num
              have hBhalf : (3260000 : ℝ) ≤ Real.exp (15 : ℝ) := by
                rw [hhalf]
                calc
                  (3260000 : ℝ) ≤ (2.7182818283 : ℝ) ^ 15 * (1 + (0 : ℝ) + (0 : ℝ)^2 / 2) := by norm_num
                  _ ≤ (Real.exp 1) ^ 15 * Real.exp (0 : ℝ) :=
                    mul_le_mul hpown hquad (by positivity) (by positivity)
              have hexplo : (3260000 : ℝ) ^ 2 ≤ Real.exp (30 : ℝ) := by
                have hsplit : Real.exp (30 : ℝ) = Real.exp (15 : ℝ) * Real.exp (15 : ℝ) := by
                  rw [← Real.exp_add]
                  congr 1
                  norm_num
                rw [hsplit]
                nlinarith [hBhalf, Real.exp_pos (15 : ℝ)]
              rw [Real.le_sqrt (by norm_num) hxp.le]
              exact hexplo.trans hxlo_6
            have hlog_le_6 : Real.log x ≤ (38.3 : ℝ) :=
              (Real.log_le_iff_le_exp hxp).mpr hxupper
            have hnum_6 : (Real.log x) ^ 3 + 208 * Real.log x ≤
                (0.0077629 * 24 : ℝ) * (3260000 : ℝ) := by
              have h1 : (Real.log x) ^ 3 ≤ (38.3 : ℝ) ^ 3 := by gcongr
              have h2 : 208 * Real.log x ≤ 208 * (38.3 : ℝ) := by gcongr
              have h3 : (38.3 : ℝ) ^ 3 + 208 * (38.3 : ℝ) ≤
                  (0.0077629 * 24 : ℝ) * (3260000 : ℝ) := by norm_num
              nlinarith
            have hnum := hnum_6
            have hsqrt_ge := hsqrt_ge_6
            have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have hpi4 : Real.pi < 4 := Real.pi_lt_four
            have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxp.le
            have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
            have h8pi_pos : 0 < 8 * Real.pi := by nlinarith [hpi3]
            have hpi_ne : (8 * Real.pi : ℝ) ≠ 0 := ne_of_gt h8pi_pos
            have hcore_psi : (Real.log x) ^ 3 < (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
              nlinarith [hnum, hlog_pos, hsqrt_nonneg, hpi3]
            have hcore_theta : (Real.log x) ^ 3 + 52 * Real.pi * Real.log x <
                (0.0077629 * 8 * Real.pi) * Real.sqrt x := by
              nlinarith [hnum, hlog_pos, hpi3, hpi4]
            -- psi_mid: sqrt x L^2 /(8 pi) < c x / L ; field_simp -> sqrt x L^3 < c*8pi*x
            have hpsi_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) <
                0.0077629 * x / Real.log x := by
              field_simp [hpi_ne, hlog_pos.ne']
              nlinarith [hcore_psi, hsqrt_sq, hsqrt_nonneg]
            have hpsi : |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x :=
              lt_trans hpsi_b hpsi_mid
            -- theta_mid: (sqrt x L^2 /(8pi) + 6.5 sqrt x) < c x / L
            have htheta_mid : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x <
                0.0077629 * x / Real.log x := by
              field_simp [hpi_ne, hlog_pos.ne']
              nlinarith [hcore_theta, hsqrt_sq, hsqrt_nonneg]
            have htheta : |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x := by
              have hadd : |Chebyshev.psi x - x| + 6.5 * Real.sqrt x <
                  Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) + 6.5 * Real.sqrt x := by
                nlinarith [hpsi_b]
              exact lt_of_le_of_lt hterr (lt_trans hadd htheta_mid)
            exact ⟨hpsi, htheta⟩

