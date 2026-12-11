-- Prove2me | solution 1 for SpecialFunctionMonotonicity.gautschi_taylor_linear_vanish_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:59:56.413923+00:00
-- url     : https://prove2.me/submissions/55a981ab-49e2-470d-8214-403c27d52677

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
open SpecialFunctionMonotonicity

theorem solution (p d a : Int) (hp : 0 < p) (hpd : p < d) :
    (0 ≤ (d - p) * (p - 2 * a) ↔ 2 * a ≤ p) ∧
    ((d - p) * (p - 2 * a) = 0 ↔ 2 * a = p) ∧
    (0 < (d - p) * p) := by
  have h : 0 < d - p := by omega
  refine ⟨?_, ?_, mul_pos h hp⟩
  · constructor
    · intro x; have := (mul_nonneg_iff_of_pos_left h).1 x; omega
    · intro x; exact mul_nonneg h.le (by omega)
  · constructor
    · intro x; rcases mul_eq_zero.1 x with y | y <;> omega
    · intro x; have : p - 2 * a = 0 := by omega
      rw [this]; simp
