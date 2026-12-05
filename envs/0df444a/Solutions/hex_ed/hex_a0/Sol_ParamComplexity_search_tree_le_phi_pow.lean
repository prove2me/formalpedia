-- Prove2me | solution 1 for ParamComplexity.search_tree_le_phi_pow
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:57:26.2934+00:00
-- url     : https://prove2.me/submissions/631b5a6d-eba2-411c-966d-565abe4bd704

import Mathlib

theorem solution (T : ℕ → ℕ) (h0 : T 0 ≤ 1) (h1 : T 1 ≤ 1)
    (hrec : ∀ k ≥ 2, T k ≤ T (k - 1) + T (k - 2)) :
    ∀ k : ℕ, (T k : ℝ) ≤ 1.6181 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simpa using h0
    | 1, _ => simpa using (by exact_mod_cast h1 : (T 1 : ℝ) ≤ 1).trans (by norm_num)
    | n + 2, ih =>
      have hr : (T (n + 2) : ℝ) ≤ T (n + 1) + T n := by
        exact_mod_cast hrec (n + 2) (by omega)
      have a := ih (n + 1) (by omega)
      have b := ih n (by omega)
      have hp : (0 : ℝ) ≤ 1.6181 ^ n := by positivity
      have key : (1.6181 : ℝ) + 1 ≤ 1.6181 ^ 2 := by norm_num
      calc (T (n + 2) : ℝ) ≤ 1.6181 ^ (n + 1) + 1.6181 ^ n := by linarith
        _ = 1.6181 ^ n * (1.6181 + 1) := by ring
        _ ≤ 1.6181 ^ n * 1.6181 ^ 2 := mul_le_mul_of_nonneg_left key hp
        _ = 1.6181 ^ (n + 2) := by ring
