-- Prove2me | solution 1 for HumanAIProd.example_C_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:52.660669+00:00
-- url     : https://prove2.me/submissions/df6a2320-1a7e-4e3b-a561-af0c70146c5e

import Mathlib
import Definitions.hex_24.hex_7d.Def_MDPFinance_FinancialMarkets_Utility

open Set Filter MDPFinance.FinancialMarkets

theorem solution (b : ℝ) (hb : 0 < b) (x : ℝ) (hx : 0 < x)
    (hreg1 : max (2 * b) 1 < 2 * b * Real.log x + 1)
    (hreg2 : 2 * b * Real.log x + 1 < (Real.sqrt 5 + 1) * b) :
    0 ≤ Real.log x + b * Real.log x ^ 2 ∧
      0 < deriv (fun y => Real.log y + b * Real.log y ^ 2) x ∧
      deriv (deriv (fun y => Real.log y + b * Real.log y ^ 2)) x < 0 ∧
      0 < deriv (arrowPrattCoefficient (fun y => Real.log y + b * Real.log y ^ 2)) x := by
  let p := fun y : ℝ => Real.log y + b * Real.log y ^ 2
  let z := fun y : ℝ => 2*b*Real.log y + 1
  have hp (y : ℝ) (hy : 0 < y) : HasDerivAt p (z y / y) y := by
    have h := Real.hasDerivAt_log hy.ne'
    convert! h.add ((h.pow 2).const_mul b) using 1
    dsimp [z]
    field_simp
    ring
  have hz (y : ℝ) (hy : 0 < y) : HasDerivAt z (2*b/y) y := by
    convert! ((Real.hasDerivAt_log hy.ne').const_mul (2*b)).add_const 1 using 1
  have hp2 (y : ℝ) (hy : 0 < y) : deriv (deriv p) y = (2*b - z y) / y^2 := by
    have h : HasDerivAt (deriv p) ((2*b/y*y - z y * 1)/y^2) y := by
      apply ((hz y hy).div (hasDerivAt_id' y) hy.ne').congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hy] with t ht using (hp t ht).deriv
    rw [h.deriv, div_mul_cancel₀ _ hy.ne', mul_one]
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hreg1
  have hlog : 0 ≤ Real.log x := by nlinarith
  have hxz : 0 < z x := by unfold z; linarith
  have ha : HasDerivAt (arrowPrattCoefficient p)
      ((4*b^2 + 2*b*z x - z x^2)/(x*z x)^2) x := by
    have he : HasDerivAt (fun y => (z y - 2*b)/(y*z y))
        ((4*b^2 + 2*b*z x - z x^2)/(x*z x)^2) x := by
      convert! ((hz x hx).sub_const (2*b)).div ((hasDerivAt_id' x).mul (hz x hx))
        (mul_pos hx hxz).ne' using 1
      simp only [Pi.mul_apply]
      field_simp
      ring
    apply he.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx, (hz x hx).continuousAt.eventually (lt_mem_nhds hxz)] with y hy hy'
    change 0 < z y at hy'
    unfold arrowPrattCoefficient
    rw [hp2 y hy, (hp y hy).deriv]
    field_simp
    ring
  change 0 ≤ p x ∧ 0 < deriv p x ∧ deriv (deriv p) x < 0 ∧ 0 < deriv (arrowPrattCoefficient p) x
  rw [(hp x hx).deriv, hp2 x hx, ha.deriv]
  refine ⟨add_nonneg hlog (mul_nonneg hb.le (sq_nonneg _)), div_pos hxz hx,
    div_neg_of_neg_of_pos (sub_neg.2 h1) (sq_pos_of_pos hx), ?_⟩
  apply div_pos _ (sq_pos_of_pos (mul_pos hx hxz))
  have ht : z x - b < Real.sqrt 5 * b := by unfold z; linarith
  have hl : 0 < z x - b := by unfold z; linarith
  have hh := pow_lt_pow_left₀ ht hl.le (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)] at hh
  linarith
