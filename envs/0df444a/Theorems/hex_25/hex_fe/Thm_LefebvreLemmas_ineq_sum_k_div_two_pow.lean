-- Prove2me | Theorems.hex_25.hex_fe.Thm_LefebvreLemmas_ineq_sum_k_div_two_pow
-- name    : LefebvreLemmas.ineq_sum_k_div_two_pow
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:21.008482+00:00
-- url     : https://prove2.me/theorems/25fe94cf-17c4-55ba-a8da-206c0e179b29
-- title:
--   Sum k div two pow
-- statement:
--   For every integer $n \ge 0$,
--   $$\sum_{k=0}^{n} \frac{k}{2^k} = 2 - \frac{n+2}{2^n}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_sum_k_div_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) / 2 ^ k = 2 - ((n : ℝ) + 2) / 2 ^ n := by sorry

end LefebvreLemmas
