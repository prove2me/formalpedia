-- Prove2me | Theorems.hex_11.hex_16.Thm_LefebvreLemmas_ineq_bernoulli_second_order
-- name    : LefebvreLemmas.ineq_bernoulli_second_order
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:52.443484+00:00
-- url     : https://prove2.me/theorems/1116539d-db6c-585e-91bd-0994052ddd05
-- title:
--   Bernoulli second order
-- statement:
--   For every real $x \ge 0$ and every integer $n \ge 0$,
--   $$1 + nx + \frac{n(n-1)}{2}\,x^2 \le (1+x)^n.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (second-order Bernoulli inequality, truncated binomial expansion).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_bernoulli_second_order (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1 + n * x + (n : ℝ) * ((n : ℝ) - 1) / 2 * x ^ 2 ≤ (1 + x) ^ n := by sorry

end LefebvreLemmas
