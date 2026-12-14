-- Prove2me | solution 1 for FourCubes.Minimum.integral_cross_multiply_of_equal_inverse
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:52:56.437292+00:00
-- url     : https://prove2.me/submissions/4d02e7a9-71b2-452d-be3c-a963395fc466

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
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
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue

set_option autoImplicit false


section


namespace FourCubes.Minimum

open Polynomial





















/-- A quotient representation used by the pole obstruction gives a
cross-multiplied identity at every integer point where a second
representation of the same inverse coordinate is defined. -/
theorem _root_.solution {σ : Type*}
    (A B : MvPolynomial σ ℤ) (C D : MvPolynomial σ ℚ)
    (hB : B ≠ 0) (hD : D ≠ 0)
    (h : let F := FractionRing (MvPolynomial σ ℚ);
      algebraMap _ F (MvPolynomial.map (algebraMap ℤ ℚ) A) /
          algebraMap _ F (MvPolynomial.map (algebraMap ℤ ℚ) B) =
        algebraMap _ F C / algebraMap _ F D)
    (s : σ → ℤ) (u : ℤ) (hs : D.eval (fun i => (s i : ℚ)) ≠ 0)
    (hu : C.eval (fun i => (s i : ℚ)) = D.eval (fun i => (s i : ℚ)) * (u : ℚ)) :
    A.eval s = B.eval s * u := by
  let g := MvPolynomial.map (σ := σ) (algebraMap ℤ ℚ)
  let F := FractionRing (MvPolynomial σ ℚ)
  let f := algebraMap (MvPolynomial σ ℚ) F
  have hgi := MvPolynomial.map_injective (σ := σ) (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
  have hfi := IsFractionRing.injective (MvPolynomial σ ℚ) F
  have hB' : f (g B) ≠ 0 := (map_ne_zero_iff (f.comp g) (hfi.comp hgi)).mpr hB
  have hD' : f D ≠ 0 := (map_ne_zero_iff f hfi).mpr hD
  change f (g A) / f (g B) = f C / f D at h
  have he : g A * D = C * g B := hfi (by
    simpa only [map_mul] using (div_eq_div_iff hB' hD').mp h)
  let ev := MvPolynomial.eval (fun i => (s i : ℚ))
  have hs' (P : MvPolynomial σ ℤ) : ev (g P) = (P.eval s : ℚ) := by
    exact (MvPolynomial.eval_map (algebraMap ℤ ℚ) _ _).trans
      (MvPolynomial.eval₂_comp (algebraMap ℤ ℚ) s P).symm
  have hpoint := congrArg ev he
  change ev (g A * D) = ev (C * g B) at hpoint
  simp only [map_mul, hs'] at hpoint
  change ev C = ev D * (u : ℚ) at hu
  rw [hu] at hpoint
  have hh : (A.eval s : ℚ) * ev D = ((B.eval s : ℚ) * (u : ℚ)) * ev D := by
    calc
      _ = (ev D * (u : ℚ)) * (B.eval s : ℚ) := hpoint
      _ = _ := by ring
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_mul]
  exact mul_right_cancel₀ hs hh

end FourCubes.Minimum

end
