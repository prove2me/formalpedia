-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_kong_known_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:46.717482+00:00
-- url     : https://prove2.me/submissions/e3db8342-0baf-414b-bdcc-01e4171dd618

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

lemma binRegret_known_uninf (f : ℝ → ℝ → ℝ) (lam u v : ℝ) :
    binRegret f 0 1 lam u v 1 1 =
      ((1 - lam) * u + lam * v) * (f (lam * v / ((1 - lam) * u + lam * v)) lam
          - lam * v / ((1 - lam) * u + lam * v)) ^ 2
      + ((1 - lam) * (1 - u) + lam * (1 - v)) * (f (lam * (1 - v) / ((1 - lam) * (1 - u) + lam * (1 - v))) lam
          - lam * (1 - v) / ((1 - lam) * (1 - u) + lam * (1 - v))) ^ 2 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false, wavg]
  simp only [mul_one, mul_zero, zero_add, sub_self, zero_mul, add_zero]
  have h2 : lam / (1 - lam + lam) = lam := by rw [sub_add_cancel, div_one]
  rw [h2]

lemma kong_apply (e x₁ x₂ M O : ℝ) (h1 : 0 < x₁) (h1' : x₁ < 1) (h2 : 0 < x₂) (h2' : x₂ < 1)
    (hM : (x₁ + x₂) / 2 / (1 - (x₁ + x₂) / 2) = M) (hO : (1 - x₁) * (1 - x₂) / (x₁ * x₂) = O) :
    (1 - (x₁ + x₂) / 2) ^ e * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ e * x₁ * x₂ + ((x₁ + x₂) / 2) ^ e * (1 - x₁) * (1 - x₂))
      = 1 / (1 + M ^ e * O) := by
  have hm0 : 0 < (x₁ + x₂) / 2 := by linarith
  have hm1 : 0 < 1 - (x₁ + x₂) / 2 := by linarith
  have hA : 0 < (1 - (x₁ + x₂) / 2) ^ e := Real.rpow_pos_of_pos hm1 e
  have hB : 0 < ((x₁ + x₂) / 2) ^ e := Real.rpow_pos_of_pos hm0 e
  rw [← hM, ← hO, Real.div_rpow hm0.le hm1.le]
  generalize (1 - (x₁ + x₂) / 2) ^ e = A at hA ⊢
  generalize ((x₁ + x₂) / 2) ^ e = B at hB ⊢
  have hx : 0 < x₁ * x₂ := mul_pos h1 h2
  field_simp

theorem binRegret_kong_known_ge (l : ℝ) (hl : l ≤ 1) :
    (2599/100000 : ℝ) ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      0 1 (22/25) 0 (953/1000) 1 1 := by
  rw [binRegret_known_uninf]
  have e1 : (1 - (22/25:ℝ)) * 0 + 22/25 * (953/1000) = 10483/12500 := by norm_num
  have e2 : (1 - (22/25:ℝ)) * (1 - 0) + 22/25 * (1 - 953/1000) = 2017/12500 := by norm_num
  have e3 : (22/25:ℝ) * (1 - 953/1000) / (2017/12500) = 517/2017 := by norm_num
  rw [e1, e2, e3]
  rw [kong_apply (2 * l - 1) (517/2017) (22/25) (57299/43551) (2250/5687) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hy : (57299/43551:ℝ) ^ (2 * l - 1) ≤ 57299/43551 := by
    calc (57299/43551:ℝ) ^ (2 * l - 1) ≤ (57299/43551:ℝ) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 57299/43551 := Real.rpow_one _
  have hy0 : 0 ≤ (57299/43551:ℝ) ^ (2 * l - 1) := Real.rpow_nonneg (by norm_num) _
  have hf : 1 / (1 + (57299/43551:ℝ) * (2250/5687)) ≤ 1 / (1 + (57299/43551:ℝ) ^ (2 * l - 1) * (2250/5687)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hsq : (1 / (1 + (57299/43551:ℝ) * (2250/5687)) - 517/2017) ^ 2 ≤
      (1 / (1 + (57299/43551:ℝ) ^ (2 * l - 1) * (2250/5687)) - 517/2017) ^ 2 := by
    have hc : (517/2017:ℝ) ≤ 1 / (1 + (57299/43551:ℝ) * (2250/5687)) := by norm_num
    nlinarith
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 10483/12500)
    (sq_nonneg ((fun x₁ x₂ : ℝ => (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (22/25 * (953/1000) / (10483/12500)) (22/25)
        - 22/25 * (953/1000) / (10483/12500)))
  have hnum : (2599/100000:ℝ) ≤ 2017/12500 * (1 / (1 + (57299/43551:ℝ) * (2250/5687)) - 517/2017) ^ 2 := by
    norm_num
  nlinarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (l : ℝ) (hl : l ≤ 1) :
    (2599/100000 : ℝ) ≤ binRegret (fun x₁ x₂ =>
        (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
          ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      0 1 (22/25) 0 (953/1000) 1 1 :=
  PriorAgnosticAgg.binRegret_kong_known_ge l hl
