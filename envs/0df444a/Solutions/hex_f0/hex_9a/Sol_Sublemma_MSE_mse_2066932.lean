-- Prove2me | solution 1 for Sublemma.MSE.mse_2066932
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:52:29.608478+00:00
-- url     : https://prove2.me/submissions/645c2651-0e4c-4be1-9f44-2309fcb20cd5

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

theorem solution : (let s := Real.sqrt 2
     let u := 9*(1-2*s)^2/(1+s)^4
     let v := 3/(4*s)*(1+s)
     u^2-4482*u+3969=0 ∧ 32*v^2-48*v+9=0) ∧
    16*(3*Real.sqrt 3/4)^2 = 27 ∧
    9*(2*Real.sqrt 7/3)^2 = 28 ∧
    256*(3*Real.sqrt (Real.sqrt 11)/4)^4 = 891 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h11b : Real.sqrt (Real.sqrt 11) ^ 2 = Real.sqrt 11 :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s u v
    have hu : u = 2241 - 1584 * s := by
      have hne : (1 + s) ^ 4 ≠ 0 := by positivity
      show 9*(1-2*s)^2/(1+s)^4 = _
      rw [div_eq_iff hne]
      have : s ^ 2 = 2 := h2
      linear_combination (19044 - (2241 - 1584 * s) * (s ^ 2 + 4 * s + 8)) * this
    have hv : v = 3/4 + 3 * s / 8 := by
      show 3/(4*s)*(1+s) = _
      have hs0 : s ≠ 0 := h2p.ne'
      have : s ^ 2 = 2 := h2
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linear_combination (-3/2 : ℝ) * this
    rw [hu, hv]
    have : s ^ 2 = 2 := h2
    exact ⟨by linear_combination (1584 ^ 2 : ℝ) * this, by linear_combination (9/2 : ℝ) * this⟩
  · rw [div_pow, mul_pow, h3]; norm_num
  · rw [div_pow, mul_pow, h7]; norm_num
  · have : (3 * Real.sqrt (Real.sqrt 11) / 4) ^ 4 = 81 * 11 / 256 := by
      have e : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h11b, h11]
      rw [div_pow, mul_pow, e]; norm_num
    rw [this]; norm_num
