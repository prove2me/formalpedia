-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.impulseOccupiedCDFAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:49:56.339687+00:00
-- url     : https://prove2.me/submissions/e7a09909-2ad8-4b55-b1d5-b15ef2306545

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-- The first killed interval and the identical post-payment cycles have
exactly one scale denominator left after summing their occupation rewards. -/
theorem solution (W J : ℝ → ℝ) (x a y d F₀ F₁ : ℝ)
    (hb : W (a+d) ≠ 0) (hd : W (a+d)-W a ≠ 0)
    (first : F₀ = W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0) +
      W (a-x) / W (a+d) * F₁)
    (reset : F₁ = W a * J (y+d) / W (a+d) - J y + W a / W (a+d) * F₁) :
    F₀ = W (a-x) * ((J (y+d) - J y) / (W (a+d) - W a)) - J (max (y-x) 0) := by
  have hc : (W (a+d)-W a) * (J (y+d) + F₁) =
      W (a+d) * (J (y+d)-J y) := by
    field_simp [hb] at reset
    linear_combination reset
  have he : J (y+d) + F₁ = W (a+d) * (J (y+d)-J y) / (W (a+d)-W a) :=
    (eq_div_iff hd).mpr (by rw [mul_comm]; exact hc)
  calc
    F₀ = W (a-x) / W (a+d) * (J (y+d) + F₁) - J (max (y-x) 0) := by
      rw [first]; ring
    _ = _ := by rw [he]; field_simp [hb, hd]
