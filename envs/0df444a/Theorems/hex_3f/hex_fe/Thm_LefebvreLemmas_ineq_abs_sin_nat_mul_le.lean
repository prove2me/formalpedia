-- Prove2me | Theorems.hex_3f.hex_fe.Thm_LefebvreLemmas_ineq_abs_sin_nat_mul_le
-- name    : LefebvreLemmas.ineq_abs_sin_nat_mul_le
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:52.076494+00:00
-- url     : https://prove2.me/theorems/3ffeca0e-379e-5d84-a5c6-f1069de4283e
-- title:
--   Abs sin nat mul le
-- statement:
--   For every real $x$ and every integer $n \ge 0$,
--   $$|\sin(nx)| \le n\,|\sin x|.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_abs_sin_nat_mul_le (x : ℝ) (n : ℕ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by sorry

end LefebvreLemmas
