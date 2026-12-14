-- Prove2me | solution 1 for FourCubes.Minimum.minimum_test_gcd_scalar
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:06:45.019061+00:00
-- url     : https://prove2.me/submissions/6826c6ea-790d-44fe-aed9-760a360dcee4

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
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
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Theorems.hex_8b.hex_ea.Thm_FourCubes_Minimum_minimum_test_canonical_common_divisors
import Theorems.hex_57.hex_4f.Thm_FourCubes_Minimum_mvPolynomial_fraction_common_divisor

set_option autoImplicit false


section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial







































section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)











private theorem minimumSelectPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (r : MinimumGcdRow) (Q : Quadruple R) :
    (f (minimumSelectPair ω r Q).1, f (minimumSelectPair ω r Q).2) =
      minimumSelectPair (f ω) r (Q.map f) := by
  have h (i : Fin 4) : f (![Q.x, Q.y, Q.z, Q.w] i) =
      ![(Q.map f).x, (Q.map f).y, (Q.map f).z, (Q.map f).w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, map_add, map_mul, h, pairRoot, map_pow]











end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















































































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial



section FractionCoefficients

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]





end FractionCoefficients

/-- The integral gcd used in §5.1 and the specified test table entry
differ by a nonzero scalar after passing to the coefficient field. -/
theorem _root_.solution {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdNormalization_E K] [IsFractionRing p2m_FourCubes_MinimumGcdNormalization_E K]
    (r : Fin 11) :
    ∃ c : K, c ≠ 0 ∧
      map (algebraMap p2m_FourCubes_MinimumGcdNormalization_E K) (minimumSelectedGcd minimumTestH r) =
        C c * minimumTestCanonicalGcd (algebraMap p2m_FourCubes_MinimumGcdNormalization_E K) r := by
  let f := algebraMap p2m_FourCubes_MinimumGcdNormalization_E K
  let p := minimumSelectPair (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdNormalization_E)) (minimumGcdRow r) minimumTestH
  letI : GCDMonoid (MvPolynomial TestVariable p2m_FourCubes_MinimumGcdNormalization_E) := UniqueFactorizationMonoid.toGCDMonoid _
  let d := minimumTestCanonicalGcd f r
  let G := map f (gcd p.1 p.2)
  have h := minimumSelectPair_map (map f : MvPolynomial TestVariable p2m_FourCubes_MinimumGcdNormalization_E →+* MvPolynomial TestVariable K)
    (C (QuadraticAlgebra.omega : p2m_FourCubes_MinimumGcdNormalization_E)) (minimumGcdRow r) minimumTestH
  have hpair : (map f p.1, map f p.2) = minimumTestRow f r := by
    simpa only [map_C, minimumTestRow, minimumTestHOver, p] using h
  have hA : map f p.1 = (minimumTestRow f r).1 := congrArg Prod.fst hpair
  have hB : map f p.2 = (minimumTestRow f r).2 := congrArg Prod.snd hpair
  have hcanon := minimum_test_canonical_common_divisors f (IsFractionRing.injective p2m_FourCubes_MinimumGcdNormalization_E K) r
  have h1 : G ∣ d := (hcanon G).mp
    ⟨hA ▸ map_dvd (map f) (gcd_dvd_left p.1 p.2), hB ▸ map_dvd (map f) (gcd_dvd_right p.1 p.2)⟩
  obtain ⟨hdA,hdB⟩ := (hcanon d).mpr dvd_rfl
  have h2 : d ∣ G := mvPolynomial_fraction_common_divisor p.1 p.2 d (hA.symm ▸ hdA) (hB.symm ▸ hdB)
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h2 h1
  obtain ⟨c,hc,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  refine ⟨c,hc.ne_zero,?_⟩
  change G = C c * d
  rw [← hu, he, mul_comm]













end FourCubes.Minimum

end
