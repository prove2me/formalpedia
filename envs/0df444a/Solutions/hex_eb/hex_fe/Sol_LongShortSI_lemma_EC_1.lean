-- Prove2me | solution 1 for LongShortSI.lemma_EC_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T21:23:04.461786+00:00
-- url     : https://prove2.me/submissions/22aacf38-7e2d-4647-906d-1f9cbf4c4a27

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms

open scoped NNReal

namespace LongShortSI.EC1Aux

open LongShortSI

/-- The second-order expansion of the period-2 profit around `p`. -/
lemma profit_expand (a d : ℝ) (I w q p : Product → ℝ) :
    resellerProfit2 a d I w q - resellerProfit2 a d I w p =
      (a - 2 * (p .A + I .A) - 2 * d * (p .B + I .B) - w .A) * (q .A - p .A) +
      (a - 2 * (p .B + I .B) - 2 * d * (p .A + I .A) - w .B) * (q .B - p .B) -
      ((q .A - p .A) ^ 2 + (q .B - p .B) ^ 2 + 2 * d * (q .A - p .A) * (q .B - p .B)) := by
  simp only [resellerProfit2, marketPrice, Product.other]
  ring

/-- KKT conditions for `(pA, pB)` in the coordinates `xA = ŵ_A2 − w_A2`, `xB = ŵ_B2 − w_B2`. -/
lemma kkt (d xA xB pA pB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hpA : pA = if d * xB ≤ xA ∧ d * xA ≤ xB then (xA - d * xB) / (2 * (1 - d ^ 2))
      else if 0 ≤ xA ∧ xB < d * xA then xA / 2 else 0)
    (hpB : pB = if d * xA ≤ xB ∧ d * xB ≤ xA then (xB - d * xA) / (2 * (1 - d ^ 2))
      else if 0 ≤ xB ∧ xA < d * xB then xB / 2 else 0) :
    0 ≤ pA ∧ 0 ≤ pB ∧ xA - 2 * pA - 2 * d * pB ≤ 0 ∧ xB - 2 * pB - 2 * d * pA ≤ 0 ∧
      (xA - 2 * pA - 2 * d * pB) * pA = 0 ∧ (xB - 2 * pB - 2 * d * pA) * pB = 0 := by
  have hD : 0 < 1 - d ^ 2 := by nlinarith
  by_cases h1 : d * xB ≤ xA ∧ d * xA ≤ xB
  · have h1' : d * xA ≤ xB ∧ d * xB ≤ xA := ⟨h1.2, h1.1⟩
    rw [if_pos h1] at hpA; rw [if_pos h1'] at hpB
    have gA : xA - 2 * pA - 2 * d * pB = 0 := by
      rw [hpA, hpB]; field_simp; ring
    have gB : xB - 2 * pB - 2 * d * pA = 0 := by
      rw [hpA, hpB]; field_simp; ring
    refine ⟨?_, ?_, gA.le, gB.le, by rw [gA]; ring, by rw [gB]; ring⟩
    · rw [hpA]; apply div_nonneg <;> linarith [h1.1]
    · rw [hpB]; apply div_nonneg <;> linarith [h1.2]
  · have h1' : ¬ (d * xA ≤ xB ∧ d * xB ≤ xA) := fun h => h1 ⟨h.2, h.1⟩
    rw [if_neg h1] at hpA; rw [if_neg h1'] at hpB
    by_cases h2 : 0 ≤ xA ∧ xB < d * xA
    · rw [if_pos h2] at hpA
      have h3 : ¬ (0 ≤ xB ∧ xA < d * xB) := by
        rintro ⟨h3a, h3b⟩
        nlinarith [mul_le_mul_of_nonneg_left h2.2.le hd0]
      rw [if_neg h3] at hpB
      subst hpA hpB
      refine ⟨by linarith [h2.1], le_rfl, by linarith, by nlinarith [h2.2], by ring, by ring⟩
    · rw [if_neg h2] at hpA
      by_cases h3 : 0 ≤ xB ∧ xA < d * xB
      · rw [if_pos h3] at hpB
        subst hpA hpB
        refine ⟨le_rfl, by linarith [h3.1], by nlinarith [h3.2], by linarith, by ring, by ring⟩
      · rw [if_neg h3] at hpB
        subst hpA hpB
        simp only [mul_zero, sub_zero, le_refl, true_and, and_true]
        by_contra hc
        rw [not_and_or, not_le, not_le] at hc
        rcases hc with hc | hc
        · by_cases hB : d * xA ≤ xB
          · have hlt : xA < d * xB := by
              by_contra h'; exact h1 ⟨le_of_not_gt h', hB⟩
            exact h3 ⟨by nlinarith, hlt⟩
          · exact h2 ⟨hc.le, lt_of_not_ge hB⟩
        · by_cases hA : d * xB ≤ xA
          · have hlt : xB < d * xA := by
              by_contra h'; exact h1 ⟨hA, le_of_not_gt h'⟩
            exact h2 ⟨by nlinarith, hlt⟩
          · exact h3 ⟨hc.le, lt_of_not_ge hA⟩

end LongShortSI.EC1Aux

open LongShortSI LongShortSI.EC1Aux in
theorem solution (a d : ℝ) (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (I w : Product → ℝ) (hI : Nonneg I) (hw : Nonneg w) :
    Nonneg (q2EC2 a d I w) ∧
    (∀ q, Nonneg q → resellerProfit2 a d I w q ≤ resellerProfit2 a d I w (q2EC2 a d I w)) ∧
    (∀ q, Nonneg q → resellerProfit2 a d I w q = resellerProfit2 a d I w (q2EC2 a d I w) →
      q = q2EC2 a d I w) := by
  set xA := a - 2 * (I .A + d * I .B) - w .A with hxA
  set xB := a - 2 * (I .B + d * I .A) - w .B with hxB
  have hpA : q2EC2 a d I w .A = if d * xB ≤ xA ∧ d * xA ≤ xB then
      (xA - d * xB) / (2 * (1 - d ^ 2)) else if 0 ≤ xA ∧ xB < d * xA then xA / 2 else 0 := by
    simp only [q2EC2, wbar2, what2, Product.other]
    congr 1
    · apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · congr 1; ring
    · congr 1
      · apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      · ring
  have hpB : q2EC2 a d I w .B = if d * xA ≤ xB ∧ d * xB ≤ xA then
      (xB - d * xA) / (2 * (1 - d ^ 2)) else if 0 ≤ xB ∧ xA < d * xB then xB / 2 else 0 := by
    simp only [q2EC2, wbar2, what2, Product.other]
    congr 1
    · apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · congr 1; ring
    · congr 1
      · apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      · ring
  obtain ⟨nA, nB, gA, gB, cA, cB⟩ :=
    kkt d xA xB _ _ hd0 hd1 hpA hpB
  set p := q2EC2 a d I w
  have eA : a - 2 * (p .A + I .A) - 2 * d * (p .B + I .B) - w .A = xA - 2 * p .A - 2 * d * p .B := by
    rw [hxA]; ring
  have eB : a - 2 * (p .B + I .B) - 2 * d * (p .A + I .A) - w .B = xB - 2 * p .B - 2 * d * p .A := by
    rw [hxB]; ring
  have hnn : Nonneg p := by intro i; cases i <;> assumption
  have key : ∀ q, Nonneg q → resellerProfit2 a d I w q - resellerProfit2 a d I w p =
      ((xA - 2 * p .A - 2 * d * p .B) * q .A + (xB - 2 * p .B - 2 * d * p .A) * q .B) -
      ((q .A - p .A + d * (q .B - p .B)) ^ 2 + (1 - d ^ 2) * (q .B - p .B) ^ 2) := by
    intro q _
    rw [profit_expand, eA, eB]
    linear_combination -cA - cB
  refine ⟨hnn, fun q hq => ?_, fun q hq heq => ?_⟩
  · have h := key q hq
    have t1 := mul_nonpos_of_nonpos_of_nonneg gA (hq .A)
    have t2 := mul_nonpos_of_nonpos_of_nonneg gB (hq .B)
    have hD : 0 ≤ 1 - d ^ 2 := by nlinarith
    nlinarith [sq_nonneg (q .A - p .A + d * (q .B - p .B)),
      mul_nonneg hD (sq_nonneg (q .B - p .B))]
  · have h := key q hq
    have t1 := mul_nonpos_of_nonpos_of_nonneg gA (hq .A)
    have t2 := mul_nonpos_of_nonpos_of_nonneg gB (hq .B)
    have hD : 0 < 1 - d ^ 2 := by nlinarith
    have s1 := sq_nonneg (q .A - p .A + d * (q .B - p .B))
    have s2 := mul_nonneg hD.le (sq_nonneg (q .B - p .B))
    have z2 : (1 - d ^ 2) * (q .B - p .B) ^ 2 = 0 := by linarith
    have zB : q .B - p .B = 0 := by
      rcases mul_eq_zero.mp z2 with h' | h'
      · linarith
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
    have z1 : (q .A - p .A + d * (q .B - p .B)) ^ 2 = 0 := by linarith
    have zA : q .A - p .A = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z1
      rw [zB, mul_zero, add_zero] at this; exact this
    funext i; cases i <;> linarith
