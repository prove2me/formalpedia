-- Prove2me | solution 1 for NesterovRCD.Accelerated.acdm_params
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:59.779422+00:00
-- url     : https://prove2.me/submissions/4fe789a0-c5ef-4c06-8d82-94081b6a8246

import Mathlib
import Definitions.hex_9b.hex_33.Def_NesterovRCD_HighProb_Basic
import Definitions.hex_78.hex_83.Def_NesterovRCD_Accelerated_ACDM

open NesterovRCD.Accelerated

private theorem acdm_step {n : ℕ} {σ a b : ℝ} (hn : 0 < (n : ℝ))
    (hσn : σ < (n : ℝ) ^ 2) (ha : 0 < a) (hb : 0 < b) :
    let g := gammaOf n σ a b
    let r := a ^ 2 / b ^ 2
    1 / (n : ℝ) < g ∧
    g ^ 2 - g / n = (1 - g * σ / n) * r ∧
    (∀ x : ℝ, 1 / (n : ℝ) ≤ x →
      x ^ 2 - x / n = (1 - x * σ / n) * r → x = g) ∧
    0 < 1 - g * σ / n := by
  let r := a ^ 2 / b ^ 2
  let c := (1 - σ * r) / (n : ℝ)
  let g := gammaOf n σ a b
  have hr : 0 < r := by unfold r; positivity
  have hg : g = (c + Real.sqrt (c ^ 2 + 4 * r)) / 2 := by
    simp only [g, gammaOf, c, r, mul_div_assoc]
  have hgc : 0 < g - c := by
    have hs : c < Real.sqrt (c ^ 2 + 4 * r) := by
      apply (le_abs_self c).trans_lt
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg c) (lt_add_of_pos_right _ (by positivity))
    rw [hg]
    linarith only [hs]
  have fac (x : ℝ) :
      x ^ 2 - x / n - (1 - x * σ / n) * r = (x - g) * (x + (g - c)) := by
    calc
      _ = x ^ 2 - c * x - r := by unfold c; ring
      _ = (x - g) * (x + (g - c)) := by
        rw [hg]
        linear_combination (Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * r by positivity)) / 4
  have hp : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn
  have hbn : 0 < 1 - 1 / (n : ℝ) * σ / n := by
    rw [sub_pos, div_lt_iff₀ hn, one_mul, one_div_mul_eq_div, div_lt_iff₀ hn, ← sq]
    exact hσn
  have hgt : 1 / (n : ℝ) < g := by
    by_contra! h
    have hf := mul_nonneg (sub_nonneg.mpr h) (add_pos hp hgc).le
    rw [← fac, show (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) / n by ring,
      sub_self, zero_sub] at hf
    exact (neg_lt_zero.mpr (mul_pos hbn hr)).not_ge hf
  have heq : g ^ 2 - g / n = (1 - g * σ / n) * r := by
    apply sub_eq_zero.mp
    rw [fac, sub_self, zero_mul]
  refine ⟨hgt, heq, ?_, ?_⟩
  · intro x hx hxe
    have hz := sub_eq_zero.mpr hxe
    rw [fac] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (add_pos (hp.trans_le hx) hgc).ne')
  · have hprod := mul_pos (hp.trans hgt) (sub_pos.mpr hgt)
    rw [mul_sub, ← sq, mul_one_div, heq] at hprod
    exact pos_of_mul_pos_left hprod hr.le

theorem solution (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσn : σ < (n : ℝ) ^ 2) (k : ℕ) :
    0 < acdmA n σ k ∧ 0 < acdmB n σ k ∧
    1 / (n : ℝ) ≤ acdmGamma n σ k ∧
    acdmGamma n σ k ^ 2 - acdmGamma n σ k / n
      = (1 - acdmGamma n σ k * σ / n) * (acdmA n σ k ^ 2 / acdmB n σ k ^ 2) ∧
    (∀ g : ℝ, 1 / (n : ℝ) ≤ g →
      g ^ 2 - g / n = (1 - g * σ / n) * (acdmA n σ k ^ 2 / acdmB n σ k ^ 2) →
      g = acdmGamma n σ k) ∧
    0 < acdmAlpha n σ k ∧ acdmAlpha n σ k ≤ 1 ∧
    0 < acdmBeta n σ k ∧ acdmBeta n σ k ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hab : 0 < acdmA n σ k ∧ 0 < acdmB n σ k := by
    induction k with
    | zero =>
      exact ⟨inv_pos.mpr hn', by norm_num [acdmB, coeffAB]⟩
    | succ j ih =>
      obtain ⟨hlt, -, -, hβ⟩ := acdm_step hn' hσn ih.1 ih.2
      have hb : 0 < acdmB n σ j / Real.sqrt (acdmBeta n σ j) :=
        div_pos ih.2 (Real.sqrt_pos.mpr hβ)
      have hg : 0 < acdmGamma n σ j := (one_div_pos.mpr hn').trans hlt
      exact ⟨mul_pos hg hb, hb⟩
  obtain ⟨hlt, heq, huniq, hβ⟩ := acdm_step hn' hσn hab.1 hab.2
  have hg : 0 < acdmGamma n σ k := (one_div_pos.mpr hn').trans hlt
  have hd := mul_pos hg (sub_pos.mpr hσn)
  have hnum : 0 < (n : ℝ) - acdmGamma n σ k * σ := by
    apply sub_pos.mpr
    simpa only [one_mul, acdmGamma] using (div_lt_iff₀ hn').mp (sub_pos.mp hβ)
  refine ⟨hab.1, hab.2, hlt.le, heq, huniq, div_pos hnum hd, ?_, hβ, ?_⟩
  · apply (div_le_iff₀ hd).mpr
    have hng : (1 : ℝ) ≤ acdmGamma n σ k * n := (div_le_iff₀ hn').mp hlt.le
    rw [one_mul, mul_sub, sq, ← mul_assoc]
    exact sub_le_sub (le_mul_of_one_le_left hn'.le hng) le_rfl
  · exact sub_le_self _ (div_nonneg (mul_nonneg hg.le hσ0) hn'.le)
