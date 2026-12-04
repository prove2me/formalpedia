-- Prove2me | Theorems.hex_0e.hex_6d.Thm_LefebvreLemmas_comb_sum_choose_div_succ
-- name    : LefebvreLemmas.comb_sum_choose_div_succ
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:03.01519+00:00
-- url     : https://prove2.me/theorems/0e6da24f-53f4-5396-9a73-3abd5d9279a8
-- title:
--   Choose div succ sum
-- statement:
--   For every $n \in \mathbb{N}$, $\displaystyle \sum_{k=0}^{n}\frac{1}{k+1}\binom{n}{k} = \frac{2^{n+1}-1}{n+1}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_sum_choose_div_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) / (k + 1) = (2 ^ (n + 1) - 1) / (n + 1) := by sorry
end LefebvreLemmas
