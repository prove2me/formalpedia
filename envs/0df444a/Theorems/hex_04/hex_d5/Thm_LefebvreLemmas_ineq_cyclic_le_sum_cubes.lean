-- Prove2me | Theorems.hex_04.hex_d5.Thm_LefebvreLemmas_ineq_cyclic_le_sum_cubes
-- name    : LefebvreLemmas.ineq_cyclic_le_sum_cubes
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:13.73094+00:00
-- url     : https://prove2.me/theorems/04d5d6aa-d56e-5c90-a9f4-0a791bb74699
-- title:
--   Cubes ge cyclic
-- statement:
--   For nonnegative reals $a, b, c$,
--   $$a^2 b + b^2 c + c^2 a \le a^3 + b^3 + c^3.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (special case of the rearrangement / Muirhead inequality).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_cyclic_le_sum_cubes (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 * b + b ^ 2 * c + c ^ 2 * a ≤ a ^ 3 + b ^ 3 + c ^ 3 := by sorry

end LefebvreLemmas
