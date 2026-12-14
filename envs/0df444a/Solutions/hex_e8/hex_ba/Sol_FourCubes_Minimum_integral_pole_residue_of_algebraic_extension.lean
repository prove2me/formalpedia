-- Prove2me | solution 1 for FourCubes.Minimum.integral_pole_residue_of_algebraic_extension
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:02:17.403801+00:00
-- url     : https://prove2.me/submissions/6fec778b-cd21-464d-95ec-86c282c84d6d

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
import Theorems.hex_a5.hex_16.Thm_FourCubes_Minimum_integral_pole_residue_of_finite_extension

set_option autoImplicit false


section


namespace FourCubes.Minimum

open Polynomial















/-- Only the finitely many coordinates of the algebraic point need to
belong to a finite extension. -/
theorem _root_.solution {σ K : Type*} [Fintype σ] [Field K]
    [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (den num target : MvPolynomial σ ℤ) (x : σ → K) (m : ℤ) (hm : m ≠ 0)
    (hd : MvPolynomial.aeval x den = 0) (hn : MvPolynomial.aeval x num ≠ 0)
    (ht : MvPolynomial.aeval x target ≠ 0) :
    ∃ (p : ℕ) (r : σ → ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ m ∧
      (p : ℤ) ∣ den.eval r ∧ ¬ (p : ℤ) ∣ num.eval r ∧ ¬ (p : ℤ) ∣ target.eval r := by
  let L := IntermediateField.adjoin ℚ (Set.range x)
  letI : Finite (Set.range x) := Set.finite_range x
  letI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let y (i : σ) : L := ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have hchange (P : MvPolynomial σ ℤ) : ((MvPolynomial.aeval y P : L) : K) = MvPolynomial.aeval x P := by
    let inc := IsScalarTower.toAlgHom ℤ L K
    have hg : inc.comp (MvPolynomial.aeval y) = MvPolynomial.aeval x := by
      rw [MvPolynomial.comp_aeval]
      rfl
    exact DFunLike.congr_fun hg P
  apply integral_pole_residue_of_finite_extension den num target y m hm
  · apply Subtype.ext
    change ((MvPolynomial.aeval y den : L) : K) = 0
    exact (hchange den).trans hd
  · intro h
    exact hn ((hchange num).symm.trans (congrArg (fun z : L => (z : K)) h))
  · intro h
    exact ht ((hchange target).symm.trans (congrArg (fun z : L => (z : K)) h))







end FourCubes.Minimum

end
