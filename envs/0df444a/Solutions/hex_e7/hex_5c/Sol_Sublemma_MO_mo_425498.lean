-- Prove2me | solution 1 for Sublemma.MO.mo_425498
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:46.253105+00:00
-- url     : https://prove2.me/submissions/f86dcbe9-5a0c-43ba-a313-4513fa74a3ca

import Mathlib

set_option autoImplicit false

theorem solution :
    (∀ a b x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
        (u = v ∨ u+v = 1) ∧ a*u+b*v = a*x+b*y) ∧
    2*Real.sqrt 2 < 4 := by
  constructor
  · intro a b x y hx0 hx1 hy0 hy1
    by_cases hab : 0 ≤ a * b
    · by_cases hs : a + b = 0
      · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by linarith
        exact ⟨0, 0, le_refl 0, zero_le_one, le_refl 0, zero_le_one, Or.inl rfl, by rw [ha, hb]; ring⟩
      · have hsq : 0 < (a + b) ^ 2 := by positivity
        have ht0 : 0 ≤ (a * x + b * y) * (a + b) := by
          nlinarith [mul_nonneg hx0 (sq_nonneg a), mul_nonneg hy0 (sq_nonneg b),
            mul_nonneg hab hx0, mul_nonneg hab hy0]
        have ht1 : (a * x + b * y) * (a + b) ≤ (a + b) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sq_nonneg a),
            mul_nonneg (sub_nonneg.2 hy1) (sq_nonneg b), mul_nonneg hab (sub_nonneg.2 hx1),
            mul_nonneg hab (sub_nonneg.2 hy1)]
        refine ⟨(a * x + b * y) / (a + b), (a * x + b * y) / (a + b), ?_, ?_, ?_, ?_, Or.inl rfl, ?_⟩
        · rw [div_eq_mul_inv, show (a + b)⁻¹ = (a + b) / (a + b) ^ 2 by field_simp, ← mul_div_assoc]
          exact div_nonneg ht0 hsq.le
        · rw [div_eq_mul_inv, show (a + b)⁻¹ = (a + b) / (a + b) ^ 2 by field_simp, ← mul_div_assoc,
            div_le_one hsq]
          exact ht1
        · rw [div_eq_mul_inv, show (a + b)⁻¹ = (a + b) / (a + b) ^ 2 by field_simp, ← mul_div_assoc]
          exact div_nonneg ht0 hsq.le
        · rw [div_eq_mul_inv, show (a + b)⁻¹ = (a + b) / (a + b) ^ 2 by field_simp, ← mul_div_assoc,
            div_le_one hsq]
          exact ht1
        · field_simp
    · have hab2 : a * b < 0 := not_le.mp hab
      have hne : a - b ≠ 0 := by
        intro h
        have : a = b := by linarith
        rw [this] at hab2
        nlinarith [sq_nonneg b]
      have hsq : 0 < (a - b) ^ 2 := by positivity
      have ht0 : 0 ≤ (a * x + b * y - b) * (a - b) := by
        nlinarith [mul_nonneg hx0 (sq_nonneg a), mul_nonneg (sub_nonneg.2 hy1) (sq_nonneg b),
          mul_nonneg (neg_nonneg.2 hab2.le) hx0, mul_nonneg (neg_nonneg.2 hab2.le) (sub_nonneg.2 hy1)]
      have ht1 : (a * x + b * y - b) * (a - b) ≤ (a - b) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sq_nonneg a), mul_nonneg hy0 (sq_nonneg b),
          mul_nonneg (neg_nonneg.2 hab2.le) (sub_nonneg.2 hx1), mul_nonneg (neg_nonneg.2 hab2.le) hy0]
      have e : (a - b)⁻¹ = (a - b) / (a - b) ^ 2 := by field_simp
      have u0 : 0 ≤ (a * x + b * y - b) / (a - b) := by
        rw [div_eq_mul_inv, e, ← mul_div_assoc]
        exact div_nonneg ht0 hsq.le
      have u1 : (a * x + b * y - b) / (a - b) ≤ 1 := by
        rw [div_eq_mul_inv, e, ← mul_div_assoc, div_le_one hsq]
        exact ht1
      refine ⟨(a * x + b * y - b) / (a - b), 1 - (a * x + b * y - b) / (a - b), u0, u1, by linarith,
        by linarith, Or.inr (by ring), ?_⟩
      field_simp
      ring
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
