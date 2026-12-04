-- Prove2me | Theorems.hex_2d.hex_4f.Thm_LefebvreLemmas_ineq_integral_x_mul_exp
-- name    : LefebvreLemmas.ineq_integral_x_mul_exp
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:14.650419+00:00
-- url     : https://prove2.me/theorems/2d4f4397-8419-51c3-a199-f30234738f6d
-- title:
--   Integral x exp
-- statement:
--   $$\int_0^1 x\, e^{x}\, dx = 1.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (integration by parts).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_integral_x_mul_exp : ∫ x in (0 : ℝ)..1, x * Real.exp x = 1 := by sorry

end LefebvreLemmas
