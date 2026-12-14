-- Prove2me | Theorems.hex_0e.hex_58.Thm_FourCubes_Minimum_minimum_fraction_pencil_gcd_degree
-- name    : FourCubes.Minimum.minimum_fraction_pencil_gcd_degree
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:40:50.570513+00:00
-- url     : https://prove2.me/theorems/0e581ec3-9e96-5a20-8962-43e89b17d95a
-- title:
--   Exact degree of the fraction-field pencil gcd
-- statement:
--   Over a fraction field K of the integral Eisenstein ring with decidable equality, the gcd of the two pencil polynomials in row r has natural degree exactly one if the row has a joining line and zero otherwise.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdTable.lean#L718-L736

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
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
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Theorems.hex_dd.hex_60.Thm_FourCubes_Minimum_minimum_fraction_pencil_common_degree_le
import Theorems.hex_bc.hex_67.Thm_FourCubes_Minimum_minimum_fraction_pencil_line

set_option autoImplicit false

namespace FourCubes.Minimum














































section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes





























































end ModularPencil

section FractionPencil

open Polynomial





















variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]









/-- The characteristic-zero pencil gcd degrees in all eleven rows of §2. -/
theorem minimum_fraction_pencil_gcd_degree (K : Type*) [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K]
    [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K] [DecidableEq K] (r : Fin 11) :
    let p := minimumPencilPair (algebraMap p2m_FourCubes_MinimumGcdTable_E K QuadraticAlgebra.omega) r
    (EuclideanDomain.gcd p.1 p.2).natDegree = if (minimumGcdRow r).linePair.isSome then 1 else 0 := by sorry



end FractionPencil

section CubicRows

open Polynomial

























end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum
