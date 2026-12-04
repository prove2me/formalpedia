-- Prove2me | Theorems.hex_11.hex_2c.Thm_LefebvreLemmas_ineq_central_binom_div_four_pow_le
-- name    : LefebvreLemmas.ineq_central_binom_div_four_pow_le
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:52.638239+00:00
-- url     : https://prove2.me/theorems/112c2616-5281-5035-b6f0-cd9bbb1380f9
-- title:
--   Central binom upper
-- statement:
--   For every integer $n \ge 0$,
--   $$\frac{1}{4^n}\binom{2n}{n} \le \frac{1}{\sqrt{3n+1}}.$$
--   (Equivalently $\frac{1\cdot 3 \cdots (2n-1)}{2 \cdot 4 \cdots (2n)} \le \frac{1}{\sqrt{3n+1}}$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (Wallis-type bound on the central binomial coefficient).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_central_binom_div_four_pow_le (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n ≤ 1 / Real.sqrt (3 * (n : ℝ) + 1) := by sorry

end LefebvreLemmas
