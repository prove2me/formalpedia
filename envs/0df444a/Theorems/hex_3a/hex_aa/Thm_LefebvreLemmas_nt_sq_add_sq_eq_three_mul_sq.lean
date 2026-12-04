-- Prove2me | Theorems.hex_3a.hex_aa.Thm_LefebvreLemmas_nt_sq_add_sq_eq_three_mul_sq
-- name    : LefebvreLemmas.nt_sq_add_sq_eq_three_mul_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:05:55.954901+00:00
-- url     : https://prove2.me/theorems/3aaa86b9-eff3-5d6d-b41f-a8e359a4a2be
-- title:
--   Sq add sq eq three mul sq
-- statement:
--   If $x, y, z \in \mathbb{Z}$ satisfy $x^2 + y^2 = 3z^2$, then $x = y = z = 0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **`x² + y² = 3z²` has only the trivial solution.** If integers `x, y, z` satisfy `x ^ 2 + y ^ 2 = 3 * z ^ 2`, then `x = y = z = 0` (infinite descent on `|z|`). -/
theorem nt_sq_add_sq_eq_three_mul_sq (x y z : ℤ) (h : x ^ 2 + y ^ 2 = 3 * z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  sorry

end LefebvreLemmas
