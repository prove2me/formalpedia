-- Prove2me | Theorems.hex_47.hex_f5.Thm_family088_simplex_product_maxima_periodicity
-- name    : family088_simplex_product_maxima_periodicity
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T09:13:33.505565+00:00
-- url     : https://prove2.me/theorems/47f595d2-93b7-5f5e-8569-999f925f0926
-- title:
--   The unrestricted simplex-product maxima have a sharp multiplicative period
-- statement:
--   For an integer d at least two, put c_d = (d+1)d^d/d!. For n at least two, take all finite lists of integers at least two whose sum is n, and associate to each list the product of its c_d values. There is a sequence M whose value at every n at least two is the greatest such product. For each n at least 100, M(n+13) = c_13 M(n), and no earlier uniform cutoff works. This statement is about products of simplices with factors of dimension at least two.
-- source:
--   Alexander Richard Towell, Family 088 exact optimizer result, OpenAI Math Counterexamples PR #38, PROOF.md, sections on the finite recurrence and the minimal cutoff. https://github.com/piiiico/openai-math-counterexamples/pull/38 . The pinned full Lean refactoring is in https://github.com/piiiico/openai-math-counterexamples/pull/100 .

import Mathlib

theorem family088_simplex_product_maxima_periodicity : let weight : ℕ → ℚ := fun d =>
    if 2 ≤ d then ((d + 1) * d ^ d : ℕ) / (Nat.factorial d : ℚ) else 0
  ∃ M : ℕ → ℚ,
    (∀ n : ℕ, 2 ≤ n → IsGreatest
      {v : ℚ | ∃ parts : List ℕ, parts.sum = n ∧
        (∀ d ∈ parts, 2 ≤ d) ∧ (parts.map weight).prod = v} (M n)) ∧
    (∀ n : ℕ, 100 ≤ n → M (n + 13) = weight 13 * M n) ∧
    (∀ B : ℕ, B < 100 → ¬ (∀ n : ℕ, B ≤ n → M (n + 13) = weight 13 * M n)) := by sorry
