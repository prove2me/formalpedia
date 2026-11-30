-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.table_2_thiery_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:44:08.630815+00:00
-- url     : https://prove2.me/submissions/ba835c93-f095-4d60-9d7c-cce9cec927aa

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

open WeightedThreeSetPacking.Main

namespace NFC1

theorem k1_bounds : (7370888684548 / 10000000000000 : ℝ) < kappa 1 ∧
    kappa 1 < 7370888684549 / 10000000000000 := by
  have ha : a = 5433 / 10000 := rfl
  simp only [kappa]
  constructor
  · rw [Real.lt_sqrt (by norm_num), ha]; norm_num
  · rw [Real.sqrt_lt' (by norm_num), ha]; norm_num

theorem k0_bounds : (8585387984563 / 10000000000000 : ℝ) < kappa 0 ∧
    kappa 0 < 8585387984564 / 10000000000000 := by
  have h1 := k1_bounds
  simp only [kappa] at h1 ⊢
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith [h1.1]
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith [h1.2]

theorem k0_sq : kappa 0 ^ 2 = kappa 1 := by
  simp only [kappa]; rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- generic interval evaluation of `rho (1 - s) + A s^5 + B s^7 + C s^8` -/
theorem eval (s lo hi : ℝ) (hlo : lo < s) (hhi : s < hi) (hlo0 : 0 < lo) :
    3 * (1 - hi) - (1 - lo) / lo ≤ rho (1 - s) ∧ lo ^ 5 ≤ s ^ 5 ∧ s ^ 7 ≤ hi ^ 7 ∧ lo ^ 8 ≤ s ^ 8 := by
  have hs : 0 < s := lt_trans hlo0 hlo
  refine ⟨?_, pow_le_pow_left₀ hlo0.le hlo.le 5, pow_le_pow_left₀ hs.le hhi.le 7,
    pow_le_pow_left₀ hlo0.le hlo.le 8⟩
  unfold rho
  rw [show 1 - (1 - s) = s by ring]
  have h1 : (1 - s) / s = 1 / s - 1 := by field_simp
  have h2 : (1 - lo) / lo = 1 / lo - 1 := by field_simp
  have h3 : 1 / s ≤ 1 / lo := one_div_le_one_div_of_le hlo0 hlo.le
  rw [h1, h2]; linarith

end NFC1

open NFC1 in
theorem solution :
    c < 6 / 7 * kappa 0 ^ 2 ∧
    c < rho (1 - kappa 0) + 6 / 7 * kappa 0 ^ 5 ∧
    c < rho (1 - kappa 1) + 6 / 7 * kappa 1 ^ 5 ∧
    c < rho (1 - kappa 0) + kappa 0 ^ 5 * (1 - kappa 0 ^ 2 * (1 - kappa 0)) ∧
    c < rho (1 - kappa 1) + kappa 1 ^ 5 * (1 - kappa 1 ^ 2 * (1 - kappa 1)) := by
  have hc : c = 773 / 1250 := rfl
  obtain ⟨l1, u1⟩ := k1_bounds
  obtain ⟨l0, u0⟩ := k0_bounds
  obtain ⟨r0, p5, p7, p8⟩ := eval _ _ _ l0 u0 (by norm_num)
  obtain ⟨r1, q5, q7, q8⟩ := eval _ _ _ l1 u1 (by norm_num)
  have e0 : kappa 0 ^ 5 * (1 - kappa 0 ^ 2 * (1 - kappa 0)) =
      kappa 0 ^ 5 - kappa 0 ^ 7 + kappa 0 ^ 8 := by ring
  have e1 : kappa 1 ^ 5 * (1 - kappa 1 ^ 2 * (1 - kappa 1)) =
      kappa 1 ^ 5 - kappa 1 ^ 7 + kappa 1 ^ 8 := by ring
  rw [e0, e1, k0_sq, hc]
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩ <;> norm_num at r0 r1 p5 p7 p8 q5 q7 q8 ⊢ <;> linarith
