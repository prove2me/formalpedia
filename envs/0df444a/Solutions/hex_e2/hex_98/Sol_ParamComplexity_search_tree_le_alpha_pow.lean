-- Prove2me | solution 1 for ParamComplexity.search_tree_le_alpha_pow
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:57:31.560517+00:00
-- url     : https://prove2.me/submissions/cc2c518a-44ca-4f71-b738-d771a23386fa

import Mathlib

theorem solution (T : ℕ → ℕ) (h0 : T 0 ≤ 1) (h1 : T 1 ≤ 1) (h2 : T 2 ≤ 1)
    (hrec : ∀ k ≥ 3, T k ≤ T (k - 1) + T (k - 3)) :
    ∀ k : ℕ, (T k : ℝ) ≤ 1.4656 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simpa using h0
    | 1, _ => simpa using (by exact_mod_cast h1 : (T 1 : ℝ) ≤ 1).trans (by norm_num)
    | 2, _ => exact (by exact_mod_cast h2 : (T 2 : ℝ) ≤ 1).trans (by norm_num)
    | n + 3, ih =>
      have hr : (T (n + 3) : ℝ) ≤ T (n + 2) + T n := by
        exact_mod_cast hrec (n + 3) (by omega)
      have a := ih (n + 2) (by omega)
      have b := ih n (by omega)
      have hp : (0 : ℝ) ≤ 1.4656 ^ n := by positivity
      have key : (1.4656 : ℝ) ^ 2 + 1 ≤ 1.4656 ^ 3 := by norm_num
      calc (T (n + 3) : ℝ) ≤ 1.4656 ^ (n + 2) + 1.4656 ^ n := by linarith
        _ = 1.4656 ^ n * (1.4656 ^ 2 + 1) := by ring
        _ ≤ 1.4656 ^ n * 1.4656 ^ 3 := mul_le_mul_of_nonneg_left key hp
        _ = 1.4656 ^ (n + 3) := by ring
