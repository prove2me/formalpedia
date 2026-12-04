-- Prove2me | Theorems.hex_19.hex_91.Thm_LefebvreLemmas_ineq_sum_inv_three_consecutive
-- name    : LefebvreLemmas.ineq_sum_inv_three_consecutive
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:20.830788+00:00
-- url     : https://prove2.me/theorems/1991b0f4-c5e5-52a2-abaa-11fe22912707
-- title:
--   Sum inv three consec
-- statement:
--   For every integer $n \ge 0$,
--   $$\sum_{k=1}^{n} \frac{1}{k(k+1)(k+2)} = \frac{1}{4} - \frac{1}{2(n+1)(n+2)}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (telescoping).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_sum_inv_three_consecutive (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      1 / 4 - 1 / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by sorry

end LefebvreLemmas
