-- Prove2me | Theorems.hex_28.hex_05.Thm_WeilConjectures_Etale_eq_of_mul_unit_eq
-- name    : WeilConjectures.Etale.eq_of_mul_unit_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:46.449726+00:00
-- url     : https://prove2.me/theorems/28055127-9b63-51ae-836e-c11a8d13d90f
-- title:
--   Cancellation of a unit
-- statement:
--   In a commutative ring, if $u$ is a unit and $au=b=cu$, then $a=c$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.eq_of_mul_unit_eq {A : Type*} [CommRing A] {a c b u : A} (hu : IsUnit u)
    (ha : a * u = b) (hc : c * u = b) : a = c := by sorry
