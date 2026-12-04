-- Prove2me | Theorems.hex_2e.hex_45.Thm_LefebvreLemmas_ineq_hlawka
-- name    : LefebvreLemmas.ineq_hlawka
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.742215+00:00
-- url     : https://prove2.me/theorems/2e454554-1011-530a-ad50-03547645989e
-- title:
--   Hlawka
-- statement:
--   Let $E$ be a real inner product space. For all $x, y, z \in E$,
--   $$\|x+y\| + \|y+z\| + \|z+x\| \le \|x\| + \|y\| + \|z\| + \|x+y+z\|.$$
--   (Hlawka's inequality.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Hlawka's inequality (E. Hlawka); first published in H. Hornich, Eine Ungleichung fuer Vektorlaengen, Math. Z. 48 (1942), 268-274.

import Mathlib
set_option autoImplicit false
universe u

namespace LefebvreLemmas

theorem ineq_hlawka {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z : E) :
    ‖x + y‖ + ‖y + z‖ + ‖z + x‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ := by sorry

end LefebvreLemmas
