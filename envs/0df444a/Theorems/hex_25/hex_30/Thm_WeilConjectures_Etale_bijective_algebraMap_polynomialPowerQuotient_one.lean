-- Prove2me | Theorems.hex_25.hex_30.Thm_WeilConjectures_Etale_bijective_algebraMap_polynomialPowerQuotient_one
-- name    : WeilConjectures.Etale.bijective_algebraMap_polynomialPowerQuotient_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:26.265148+00:00
-- url     : https://prove2.me/theorems/2530f32a-36d6-5a82-8690-7f4b7b7596f1
-- title:
--   $A\to A[t]/(t)$ is bijective
-- statement:
--   For a commutative ring $A$, $A\to A[t]/(t)$ is bijective.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dc.hex_9b.Def_Polynomial_PolynomialPowerQuotients

set_option autoImplicit false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

theorem WeilConjectures.Etale.bijective_algebraMap_polynomialPowerQuotient_one (A : Type) [CommRing A] :
    Function.Bijective (algebraMap A (polynomialPowerQuotient A 1)) := by sorry
