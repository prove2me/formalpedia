-- Prove2me | solution 1 for FourCubes.Minimum.mem_minimum_table_ideal_iff
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:53:48.238654+00:00
-- url     : https://prove2.me/submissions/d8a155d6-800d-4081-92a9-6f89b0bbade1

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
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
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial













private theorem minimum_table_polynomial_eval (P : MinimumTableAmbientRing) (s : TestVariable → ℚ) :
    (minimumTablePolynomialMap P).eval s =
      P.eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval s) := by
  have h : (eval s).comp minimumTablePolynomialMap.toRingHom =
      eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [minimumTablePolynomialMap]
    · intro i
      simp [minimumTablePolynomialMap]
  exact DFunLike.congr_fun h P

/-- The integer table inputs are Zariski dense in the target, in the
sense that they determine its defining ideal. -/
theorem _root_.solution (P : MinimumTableAmbientRing) :
    P ∈ minimumTableIdeal ↔ ∀ s : TestVariable → ℤ,
      P.eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval
        (fun j => (s j : ℚ))) = 0 := by
  have hk : P ∈ minimumTableIdeal ↔ minimumTablePolynomialMap P = 0 := by
    change algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
        (minimumTablePolynomialMap P) = 0 ↔ minimumTablePolynomialMap P = 0
    exact map_eq_zero_iff _ (IsFractionRing.injective _ _)
  rw [hk]
  simp_rw [← minimum_table_polynomial_eval]
  constructor
  · intro h s
    rw [h,map_zero]
  · intro h
    apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℚ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro s hs
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_range] at hs
    choose z hz using hs
    rw [map_zero, ← show (fun i => (z i : ℚ)) = s from funext hz]
    exact h z









end FourCubes.Minimum

end
