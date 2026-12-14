-- Prove2me | Theorems.hex_31.hex_84.Thm_FourCubes_Minimum_pair_sum_gcd_product
-- name    : FourCubes.Minimum.pair_sum_gcd_product
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:35:41.031899+00:00
-- url     : https://prove2.me/theorems/31849cf2-f15f-5e27-b4a8-11451f9d409e
-- title:
--   Product of pair-sum gcds in a primitive four-cube relation
-- statement:
--   In a unique factorization domain where 3 is a unit, suppose x³+a³+b³+c³=0 and no prime dividing x,a,b also divides c. For nonzero s=x+a+b+c, the product gcd(x+a,s) gcd(x+b,s) gcd(x+c,s) is associated to s.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPairSumContent.lean#L61-L104

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent

set_option autoImplicit false

namespace FourCubes.Minimum

variable {R : Type*} [CommRing R] [GCDMonoid R]





variable [IsDomain R]



/-- The product of the three pair-sum gcds is associated to the total sum
for a four-cube quadruple with no common prime divisor. -/
theorem pair_sum_gcd_product [UniqueFactorizationMonoid R] (hthree : IsUnit (3 : R))
    (x a b c : R) (hcube : x^3+a^3+b^3+c^3 = 0)
    (hprim : ∀ p : R, Prime p → p ∣ x → p ∣ a → p ∣ b → ¬ p ∣ c)
    (hs : x+a+b+c ≠ 0) :
    Associated (gcd (x+a) (x+a+b+c) * gcd (x+b) (x+a+b+c) * gcd (x+c) (x+a+b+c))
      (x+a+b+c) := by sorry









end FourCubes.Minimum
