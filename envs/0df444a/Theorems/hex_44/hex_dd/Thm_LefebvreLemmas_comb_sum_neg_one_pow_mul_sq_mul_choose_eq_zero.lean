-- Prove2me | Theorems.hex_44.hex_dd.Thm_LefebvreLemmas_comb_sum_neg_one_pow_mul_sq_mul_choose_eq_zero
-- name    : LefebvreLemmas.comb_sum_neg_one_pow_mul_sq_mul_choose_eq_zero
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:02.96759+00:00
-- url     : https://prove2.me/theorems/44dd5379-3151-5985-849b-c39fe826d7ef
-- title:
--   Alt sum sq mul choose
-- statement:
--   For every integer $n \ge 3$, $\displaystyle \sum_{k=0}^{n}(-1)^k\,k^2\binom{n}{k} = 0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_sum_neg_one_pow_mul_sq_mul_choose_eq_zero (n : ℕ) (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * k ^ 2 * n.choose k = 0 := by sorry
end LefebvreLemmas
