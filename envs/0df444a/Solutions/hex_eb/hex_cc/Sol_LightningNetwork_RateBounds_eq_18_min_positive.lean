-- Prove2me | solution 1 for LightningNetwork.RateBounds.eq_18_min_positive
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:09.288762+00:00
-- url     : https://prove2.me/submissions/8a1d833a-5605-445c-a884-9829adc1ba85

import Mathlib
import Definitions.hex_e3.hex_f6.Def_LightningNetwork_RateBounds_uniExcess

open LightningNetwork.RateBounds

private lemma quadratic_bound {α x y : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) (heq : x ^ 2 = y * (x + 1)) (hy : α ^ 2 / (1 - α) ≤ y) :
    α * x ≤ y := by
  by_contra! h
  have h₁ : α < x * (1 - α) := by
    apply (mul_lt_mul_iff_right₀ hα).mp
    rw [← sq, ← mul_assoc]
    exact ((div_le_iff₀ (sub_pos.mpr hα1)).mp hy).trans_lt
      (mul_lt_mul_of_pos_right h (sub_pos.mpr hα1))
  have h₂ : x < α * (x + 1) := by
    apply (mul_lt_mul_iff_left₀ hx).mp
    rw [← sq, heq, mul_right_comm α]
    exact mul_lt_mul_of_pos_right h (by positivity)
  linarith only [h₁, h₂]

theorem solution (B C α κ : ℝ) (hB : 0 < B) (hC : 0 < C) (hα0 : 0 < α)
    (hα1 : α < 1)
    (hκ : 1 / B * max (α ^ 2 / (1 - α)) (2 * (Real.cosh (C - α) - 1)) ≤ κ) :
    0 < uniExcess κ B C (Real.arcosh (B * κ / 2 + 1) / κ) := by
  rw [one_div, inv_mul_le_iff₀ hB, max_le_iff] at hκ
  have hprod : 0 < B * κ :=
    lt_of_lt_of_le (div_pos (pow_pos hα0 2) (sub_pos.mpr hα1)) hκ.1
  have hk : 0 < κ := pos_of_mul_pos_right hprod hB.le
  let t := Real.arcosh (B * κ / 2 + 1)
  have harg : 1 < B * κ / 2 + 1 := by linarith only [hprod]
  have ht : 0 < t := Real.arcosh_pos harg
  have hcosh : Real.cosh t = B * κ / 2 + 1 := Real.cosh_arcosh harg.le
  have htime : C - α ≤ t := by
    have h : Real.cosh (C - α) ≤ Real.cosh t := by linarith only [hκ.2, hcosh]
    exact (le_abs_self _).trans ((Real.cosh_le_cosh.mp h).trans_eq (abs_of_pos ht))
  let x := Real.exp t - 1
  have hx : 0 < x := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have heq : x ^ 2 = B * κ * (x + 1) := by
    have h := congrArg (fun z : ℝ => z * Real.exp t) hcosh
    rw [Real.cosh_eq, Real.exp_neg, div_mul_eq_mul_div, add_mul,
      inv_mul_cancel₀ (Real.exp_pos t).ne'] at h
    dsimp only [x]
    linarith only [h]
  have hfee : α / κ ≤ B / x :=
    (div_le_div_iff₀ hk hx).mpr (quadratic_bound hα0 hα1 hx heq hκ.1)
  have hstrict : C / (Real.exp κ - 1) < C / κ :=
    div_lt_div_of_pos_left hC hk (lt_sub_iff_add_lt.mpr (Real.add_one_lt_exp hk.ne'))
  have hsize := div_le_div_of_nonneg_right htime hk.le
  rw [sub_div] at hsize
  change 0 < C / (1 - Real.exp κ) + B / (Real.exp (κ * (t / κ)) - 1) + t / κ
  rw [mul_div_cancel₀ t hk.ne', ← neg_sub (Real.exp κ) 1, div_neg]
  change 0 < -(C / (Real.exp κ - 1)) + B / x + t / κ
  linarith only [hstrict, hfee, hsize]
