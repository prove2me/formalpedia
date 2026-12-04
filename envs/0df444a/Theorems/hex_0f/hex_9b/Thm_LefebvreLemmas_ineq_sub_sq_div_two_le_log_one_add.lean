-- Prove2me | Theorems.hex_0f.hex_9b.Thm_LefebvreLemmas_ineq_sub_sq_div_two_le_log_one_add
-- name    : LefebvreLemmas.ineq_sub_sq_div_two_le_log_one_add
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:00.089487+00:00
-- url     : https://prove2.me/theorems/0f9b7767-4a96-5cb4-9a2a-45b0eef33d2f
-- title:
--   Log one add ge
-- statement:
--   For every real $x \ge 0$,
--   $$x - \frac{x^2}{2} \le \log(1+x).$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (second-order Taylor lower bound for log(1+x)).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_sub_sq_div_two_le_log_one_add (x : ℝ) (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by sorry

end LefebvreLemmas
