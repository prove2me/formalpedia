-- Prove2me | Theorems.hex_31.hex_b9.Thm_FourCubes_Minimum_pole_progression_of_nonpolynomial_branches
-- name    : FourCubes.Minimum.pole_progression_of_nonpolynomial_branches
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:05:39.066395+00:00
-- url     : https://prove2.me/theorems/31b98c9f-d0ee-5e19-8a59-7e3664fa1097
-- title:
--   pole progression of nonpolynomial branches
-- statement:
--   For a finite family of nonpolynomial rational functions and integral polynomials H_j with no common prime polynomial divisor, starting at an integral point with no common prime divisor and a nonzero modulus N, choose integral numerator/denominator representations and a refinement of that progression where none of the ratios can equal an integer, in the cross-multiplied sense, and the test values have no fixed common prime divisor.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPoleProgression.lean#L129-L163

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
import Theorems.hex_0f.hex_5a.Thm_FourCubes_Minimum_pole_progression_of_fresh_residues
import Theorems.hex_77.hex_f5.Thm_FourCubes_Minimum_rational_pole_has_integral_residues

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial









/-- Simultaneously exclude one nonpolynomial inverse coordinate from each
branch, retaining the initial congruence and the local primitivity conditions. -/
theorem pole_progression_of_nonpolynomial_branches {σ ι κ : Type*} [Fintype σ]
    (branches : Finset ι) (H : κ → MvPolynomial σ ℤ)
    (inverse : ι → FractionRing (MvPolynomial σ ℚ))
    (s₀ : σ → ℤ) (N : ℕ) (hN : N ≠ 0)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval s₀)
    (hH : ∀ p : MvPolynomial σ ℚ, Prime p → ∃ j, ¬ p ∣ map (algebraMap ℤ ℚ) (H j))
    (hpole : ∀ b ∈ branches, inverse b ∉ Set.range
      (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))) :
    ∃ (num den : ι → MvPolynomial σ ℤ) (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ s₀ i [ZMOD (N : ℤ)]) ∧
      (∀ b ∈ branches, den b ≠ 0 ∧
        algebraMap _ _ (map (algebraMap ℤ ℚ) (num b)) /
          algebraMap _ _ (map (algebraMap ℤ ℚ) (den b)) = inverse b) ∧
      (∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + (M : ℤ)*t i)) ∧
      ∀ (t : σ → ℤ) b, b ∈ branches →
        ¬ ∃ u : ℤ, (num b).eval (fun i => r i + (M : ℤ)*t i) =
          (den b).eval (fun i => r i + (M : ℤ)*t i)*u := by sorry

end FourCubes.Minimum
