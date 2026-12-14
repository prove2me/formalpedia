-- Prove2me | solution 1 for FourCubes.Minimum.target_fraction_ring_trdeg_lt
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:54:41.489083+00:00
-- url     : https://prove2.me/submissions/825a68a3-4bfd-4e55-82f4-a1276bd8eea7

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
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
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField

set_option autoImplicit false


section

namespace FourCubes.Minimum

open Algebra Cardinal MvPolynomial

private theorem trdeg_fraction_ring {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] :
    trdeg K (FractionRing R) = trdeg K R := by
  letI : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have h := trdeg_add_eq K R (A := FractionRing R)
  rw [trdeg_eq_zero (R := R) (A := FractionRing R),add_zero] at h
  exact h.symm





/-- A genuine polynomial equation costs at least one in the
transcendence degree bound. -/
theorem _root_.solution {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    {n : ℕ} (a : MvPolynomial (Fin n) K →ₐ[K] R) (ha : Function.Surjective a)
    (P : MvPolynomial (Fin n) K) (hP : P ≠ 0) (hzero : a P = 0) :
    trdeg K (FractionRing R) < n := by
  rw [trdeg_fraction_ring]
  let x (i : Fin n) := a (X i)
  have hφ : aeval x = a := by
    ext i
    simp [x]
  have he : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval,hφ]
    exact (AlgHom.range_eq_top a).2 ha
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) R := by
    rw [he]
    refine ⟨fun z => ?_⟩
    exact isAlgebraic_algebraMap (⟨z, by simp⟩ : (⊤ : Subalgebra K R))
  apply lt_of_not_ge
  intro h
  have h' : #(Fin n) ≤ trdeg K R := by simpa using h
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K x h'
  have hinj := algebraicIndependent_iff_injective_aeval.mp hb.1
  rw [hφ] at hinj
  exact hP (hinj (hzero.trans (map_zero a).symm))



end FourCubes.Minimum
end
