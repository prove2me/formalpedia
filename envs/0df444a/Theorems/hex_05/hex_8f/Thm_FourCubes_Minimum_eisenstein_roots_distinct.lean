-- Prove2me | Theorems.hex_05.hex_8f.Thm_FourCubes_Minimum_eisenstein_roots_distinct
-- name    : FourCubes.Minimum.eisenstein_roots_distinct
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:32:04.333588+00:00
-- url     : https://prove2.me/theorems/058fb3e0-b023-52e5-840c-97ba4235d4f4
-- title:
--   Distinct cube roots when three is nonzero
-- statement:
--   In an integral domain let ω²+ω+1=0 and 3≠0. Then 1,ω,ω² are pairwise distinct.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumArithmetic.lean#L209-L230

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































/-- Outside characteristic three the three Eisenstein linear coefficients
remain pairwise distinct. -/
theorem eisenstein_roots_distinct {S : Type*} [CommRing S] [IsDomain S] {ω : S}
    (hω : ω^2 + ω + 1 = 0) (hthree : (3 : S) ≠ 0) :
    (1 : S) ≠ ω ∧ (1 : S) ≠ ω^2 ∧ ω ≠ ω^2 := by sorry
































































end FourCubes.Minimum
