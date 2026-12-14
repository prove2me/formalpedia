-- Prove2me | Theorems.hex_0c.hex_61.Thm_FourCubes_Minimum_minimum_row_double_dvd
-- name    : FourCubes.Minimum.minimum_row_double_dvd
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:34:40.742046+00:00
-- url     : https://prove2.me/theorems/0c61c1fc-90e7-5341-9d86-a2685b62f6bb
-- title:
--   Double-point divisibility for a row of the gcd table
-- statement:
--   Let row r have double base point i, and f map the integral Eisenstein ring to a commutative decomposition monoid ring R. At the triple s f(b_i)+t v, if t² is relatively prime to 2, then t² divides both selected row entries.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumGcdTable.lean#L1102-L1163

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

set_option autoImplicit false

namespace FourCubes.Minimum














































section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes





























































end ModularPencil

section FractionPencil

open Polynomial





















variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]













end FractionPencil

section CubicRows

open Polynomial

























end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint





/-- The vanishing of the finite axial samples at the distinguished base
point implies square divisibility along any perturbed direction. -/
theorem minimum_row_double_dvd {R : Type*} [CommRing R] [DecompositionMonoid R]
    (f : p2m_FourCubes_MinimumGcdTable_E →+* R) (r : Fin 11) (i : Fin 6) (hi : (minimumGcdRow r).doublePoint = some i)
    (v : Triple R) (s t : R) (htwo : IsRelPrime (t^2) (2 : R)) :
    let b := mapTriple f (integralMinimumBasePoint i)
    let q := minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r)
      (addTriple (scaleTriple s b) (scaleTriple t v))
    t^2 ∣ q.1 ∧ t^2 ∣ q.2 := by sorry

end DoublePoint

end FourCubes.Minimum
