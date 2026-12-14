-- Prove2me | Theorems.hex_0f.hex_5a.Thm_FourCubes_Minimum_pole_progression_of_fresh_residues
-- name    : FourCubes.Minimum.pole_progression_of_fresh_residues
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T23:01:13.890616+00:00
-- url     : https://prove2.me/theorems/0f5a04eb-422b-57a9-809e-4948ec1629c6
-- title:
--   pole progression of fresh residues
-- statement:
--   For a finite family of numerator/denominator polynomial pairs, suppose every branch admits a fresh prime residue with denominator zero and numerator nonzero modulo that prime, and with some test coordinate nonzero. Starting from a nonzero modulus and a base point without a common prime divisor, there is a refined progression on which no branch's numerator equals its denominator times an integer, and there is no fixed common prime divisor of the test values.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumPoleProgression.lean#L100-L127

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
import Theorems.hex_53.hex_24.Thm_FourCubes_Minimum_progression_avoids_of_fresh_residues

set_option autoImplicit false

namespace FourCubes.Minimum

open MvPolynomial







/-- Finitely many inverse coordinates with fresh pole residues can all be
excluded on one affine progression inside the prescribed congruence class.
The progression still has no fixed common prime divisor of the test values. -/
theorem pole_progression_of_fresh_residues {σ ι κ : Type*}
    (branches : Finset ι) (H : κ → MvPolynomial σ ℤ)
    (num den : ι → MvPolynomial σ ℤ) (s₀ : σ → ℤ) (N : ℕ) (hN : N ≠ 0)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval s₀)
    (hlocal : ∀ b ∈ branches, ∀ m : ℕ, m ≠ 0 → ∃ (p : ℕ) (r : σ → ℤ) (j : κ),
      p.Prime ∧ ¬ p ∣ m ∧ (p : ℤ) ∣ (den b).eval r ∧
        ¬ (p : ℤ) ∣ (num b).eval r ∧ ¬ (p : ℤ) ∣ (H j).eval r) :
    ∃ (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ s₀ i [ZMOD (N : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + (M : ℤ)*t i)) ∧
      ∀ (t : σ → ℤ) b, b ∈ branches →
        ¬ ∃ u : ℤ, (num b).eval (fun i => r i + (M : ℤ)*t i) =
          (den b).eval (fun i => r i + (M : ℤ)*t i)*u := by sorry



end FourCubes.Minimum
