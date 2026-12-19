-- Prove2me | solution 1 for AutobidInapprox.not_gadget_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:10:02.058032+00:00
-- url     : https://prove2.me/submissions/ff2af9d3-ff16-4eb2-984c-000d85549917

import Mathlib

theorem solution (ε M m₀ m : ℝ) (hε : 0 < ε) (hM : 0 < M) (hm₀ : 1 ≤ m₀) (hm : m ≤ M) :
    m * (1 / M) < m₀ * (1 + ε) ∧ M * (1 / M) + (1 + 2 * ε) = 2 + 2 * ε ∧
    (1 + ε) + 1 < 2 + 2 * ε := by
  have h1 : m * (1 / M) ≤ 1 := by
    rw [mul_one_div, div_le_one hM]; exact hm
  refine ⟨by nlinarith, ?_, by linarith⟩
  field_simp
  ring
