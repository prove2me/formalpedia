-- Prove2me | solution 1 for AutobidInapprox.nand_gadget_arith
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:07:54.440016+00:00
-- url     : https://prove2.me/submissions/cf7884b8-a0d1-4f1f-98a0-3dc27f7a9bc1

import Mathlib

theorem solution (ε M m₀ m m' : ℝ) (hε : 0 < ε) (hM : 0 < M) (hm₀ : 1 ≤ m₀)
    (hm : m ≤ M) (hm' : m' ≤ M) :
    m * (1 / (2 * M)) < m₀ * (1 / 2 + ε) ∧ m' * (1 / (2 * M)) < m₀ * (1 / 2 + ε) ∧
    M * (1 / (2 * M)) + M * (1 / (2 * M)) + (1 + 3 * ε) = 2 + 3 * ε ∧
    (1 / 2 + ε) + (1 / 2 + ε) + 1 < 2 + 3 * ε := by
  have key : ∀ x : ℝ, x ≤ M → x * (1 / (2 * M)) < m₀ * (1 / 2 + ε) := by
    intro x hx
    have h1 : x * (1 / (2 * M)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    nlinarith
  refine ⟨key m hm, key m' hm', ?_, by linarith⟩
  field_simp
  ring
