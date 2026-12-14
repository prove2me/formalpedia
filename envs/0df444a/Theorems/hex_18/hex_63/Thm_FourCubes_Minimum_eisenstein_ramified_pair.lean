-- Prove2me | Theorems.hex_18.hex_63.Thm_FourCubes_Minimum_eisenstein_ramified_pair
-- name    : FourCubes.Minimum.eisenstein_ramified_pair
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:31:39.830122+00:00
-- url     : https://prove2.me/theorems/1863dbf8-9d54-5bca-bcfb-fdcb98c2318c
-- title:
--   Bound on the ramified factor of the other two pair factors
-- statement:
--   In an integral domain let ω²+ω+1=0 and λ=1−ω be prime. If λ does not divide y and λ³ divides x+y, then λ³ does not divide (x+ωy)(x+ω²y).
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumArithmetic.lean#L345-L364

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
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

set_option autoImplicit false

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum
















































/-- The complementary pair product has less than three factors of 1-ω
if its selected sum is divisible by that cube and y is a residue unit. -/
theorem eisenstein_ramified_pair {R : Type*} [CommRing R] [IsDomain R]
    {ω x y : R} (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (hy : ¬ (1-ω) ∣ y) (hselected : (1-ω)^3 ∣ x+y) :
    ¬ (1-ω)^3 ∣ (x+ω*y)*(x+ω^2*y) := by sorry















































end FourCubes.Minimum
