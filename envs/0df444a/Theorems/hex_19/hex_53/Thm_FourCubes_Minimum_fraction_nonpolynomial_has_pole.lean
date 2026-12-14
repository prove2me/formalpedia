-- Prove2me | Theorems.hex_19.hex_53.Thm_FourCubes_Minimum_fraction_nonpolynomial_has_pole
-- name    : FourCubes.Minimum.fraction_nonpolynomial_has_pole
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:44:22.76262+00:00
-- url     : https://prove2.me/theorems/19537c80-43cc-576b-bbfa-cc04eb88e005
-- title:
--   A prime denominator for a nonintegral fraction
-- statement:
--   Let A be a unique factorization domain with fraction field F. If x in F does not belong to the image of A, there are a,b,p in A with b nonzero, p prime, p dividing b but not a, and x=a/b in F.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumInverse.lean#L130-L163

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false

/-! The integral-preimage obstruction in Section 4, once the residue
witnesses at the poles have been constructed. -/
namespace FourCubes.Minimum











/-- A nonpolynomial element of a fraction field has a denominator
with a prime factor that does not divide its numerator. -/
theorem fraction_nonpolynomial_has_pole {A F : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field F] [Algebra A F] [IsFractionRing A F]
    (x : F) (hx : x ∉ Set.range (algebraMap A F)) :
    ∃ a b p : A, Prime p ∧ p ∣ b ∧ ¬ p ∣ a ∧ b ≠ 0 ∧
      algebraMap A F a / algebraMap A F b = x := by sorry



end FourCubes.Minimum
