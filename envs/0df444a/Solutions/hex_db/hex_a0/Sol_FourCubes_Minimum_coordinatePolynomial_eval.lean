-- Prove2me | solution 1 for FourCubes.Minimum.coordinatePolynomial_eval
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:33:19.653635+00:00
-- url     : https://prove2.me/submissions/4a99cbd8-9816-4943-b77d-6a470155f155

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

set_option autoImplicit false


section


namespace FourCubes.Minimum

open MvPolynomial

















































theorem _root_.solution {σ : Type*} (k : Bool)
    (f : MvPolynomial σ MinimumRationalEisenstein) (t : σ → ℚ) :
    (coordinatePolynomial k f).eval t =
      rationalCoordinate k (f.eval (fun i => algebraMap ℚ MinimumRationalEisenstein (t i))) := by
  classical
  unfold coordinatePolynomial
  have he := eval₂_eq (RingHom.id MinimumRationalEisenstein)
    (fun i => algebraMap ℚ MinimumRationalEisenstein (t i)) f
  change f.eval (fun i => algebraMap ℚ MinimumRationalEisenstein (t i)) = _ at he
  rw [map_sum, he, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [eval_monomial, RingHom.id_apply, Finsupp.prod, ← map_pow, ← map_prod]
  change rationalCoordinate k (f.coeff m) * (∏ i ∈ m.support, t i ^ m i) =
    rationalCoordinate k (f.coeff m * algebraMap ℚ MinimumRationalEisenstein
      (∏ i ∈ m.support, t i ^ m i))
  rw [mul_comm (f.coeff m), ← Algebra.smul_def, map_smul]
  exact mul_comm _ _





end FourCubes.Minimum

end
