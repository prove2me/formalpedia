-- Prove2me | Theorems.hex_13.hex_88.Thm_LefebvreLemmas_ineq_schur_deg_one
-- name    : LefebvreLemmas.ineq_schur_deg_one
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:10.580482+00:00
-- url     : https://prove2.me/theorems/1388d321-bb04-58e3-bbbb-177dceab7b9c
-- title:
--   Schur deg one
-- statement:
--   For all nonnegative reals $a, b, c$,
--   $$a(a-b)(a-c) + b(b-a)(b-c) + c(c-a)(c-b) \ge 0.$$
--   (Schur's inequality with exponent $t = 1$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Schur's inequality, case t = 1 (I. Schur). Classical; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_schur_deg_one (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) := by sorry

end LefebvreLemmas
