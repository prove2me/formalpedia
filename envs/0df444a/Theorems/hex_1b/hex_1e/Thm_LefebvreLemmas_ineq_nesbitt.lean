-- Prove2me | Theorems.hex_1b.hex_1e.Thm_LefebvreLemmas_ineq_nesbitt
-- name    : LefebvreLemmas.ineq_nesbitt
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:01.689015+00:00
-- url     : https://prove2.me/theorems/1b1eafd0-36fe-525e-bbb6-356780f7d7e0
-- title:
--   Nesbitt
-- statement:
--   For all positive reals $a, b, c$,
--   $$\frac{a}{b+c} + \frac{b}{c+a} + \frac{c}{a+b} \ge \frac{3}{2}.$$
--   (Nesbitt's inequality.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   A. M. Nesbitt, Problem 15114, Educational Times (2) 3 (1903), 37-38. Classical; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_nesbitt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by sorry

end LefebvreLemmas
