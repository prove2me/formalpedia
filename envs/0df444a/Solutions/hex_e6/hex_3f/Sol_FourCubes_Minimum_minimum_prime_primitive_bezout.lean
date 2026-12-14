-- Prove2me | solution 1 for FourCubes.Minimum.minimum_prime_primitive_bezout
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:55:46.759116+00:00
-- url     : https://prove2.me/submissions/5fbb97ae-7721-4c00-9dab-ef114ae3df1e

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity

set_option autoImplicit false


section


namespace FourCubes.Minimum

open MvPolynomial












































/-- The prime-divisibility formulation of primitivity supplies the integer
Bézout certificate needed by the finite table maps. -/
theorem _root_.solution (q : Quadruple ℤ)
    (hq : minimumPrimePrimitive ![q.x,q.y,q.z,q.w]) :
    ∃ a b c d : ℤ, a*q.x + b*q.y + c*q.z + d*q.w = 1 := by
  let x := Int.gcd q.x q.y
  let y := Int.gcd q.z q.w
  let g := Int.gcd (x : ℤ) (y : ℤ)
  have hdiv (j : Fin 4) : (g : ℤ) ∣ (![q.x,q.y,q.z,q.w] : Fin 4 → ℤ) j := by
    fin_cases j
    · exact (Int.gcd_dvd_left (x : ℤ) (y : ℤ)).trans (Int.gcd_dvd_left q.x q.y)
    · exact (Int.gcd_dvd_left (x : ℤ) (y : ℤ)).trans (Int.gcd_dvd_right q.x q.y)
    · exact (Int.gcd_dvd_right (x : ℤ) (y : ℤ)).trans (Int.gcd_dvd_left q.z q.w)
    · exact (Int.gcd_dvd_right (x : ℤ) (y : ℤ)).trans (Int.gcd_dvd_right q.z q.w)
  have hg : g = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hd
    obtain ⟨j,hj⟩ := hq p hp
    exact hj ((Int.natCast_dvd_natCast.mpr hd).trans (hdiv j))
  let a := Int.gcdA (x : ℤ) (y : ℤ)
  let b := Int.gcdB (x : ℤ) (y : ℤ)
  have he : (g : ℤ) = (x : ℤ)*a + (y : ℤ)*b := Int.gcd_eq_gcd_ab _ _
  rw [hg,Nat.cast_one,show (x : ℤ) = _ from Int.gcd_eq_gcd_ab q.x q.y,
    show (y : ℤ) = _ from Int.gcd_eq_gcd_ab q.z q.w] at he
  refine ⟨Int.gcdA q.x q.y*a,Int.gcdB q.x q.y*a,Int.gcdA q.z q.w*b,Int.gcdB q.z q.w*b,?_⟩
  rw [he]
  ring

end FourCubes.Minimum

end
