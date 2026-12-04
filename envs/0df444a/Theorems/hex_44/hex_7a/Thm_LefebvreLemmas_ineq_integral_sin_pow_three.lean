-- Prove2me | Theorems.hex_44.hex_7a.Thm_LefebvreLemmas_ineq_integral_sin_pow_three
-- name    : LefebvreLemmas.ineq_integral_sin_pow_three
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.325481+00:00
-- url     : https://prove2.me/theorems/447a5f64-09b5-50fe-a1a5-82a228ae6941
-- title:
--   Integral sin cube
-- statement:
--   $$\int_0^{\pi} \sin^3 x\,dx = \frac{4}{3}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_integral_sin_pow_three : ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 3 = 4 / 3 := by sorry

end LefebvreLemmas
