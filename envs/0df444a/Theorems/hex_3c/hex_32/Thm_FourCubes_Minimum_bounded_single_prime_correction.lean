-- Prove2me | Theorems.hex_3c.hex_32.Thm_FourCubes_Minimum_bounded_single_prime_correction
-- name    : FourCubes.Minimum.bounded_single_prime_correction
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:31:16.748865+00:00
-- url     : https://prove2.me/theorems/3c320bdd-8173-5501-8dbe-b5f95afb7a90
-- title:
--   Bounded exponent of a single prime correction
-- statement:
--   In a unique factorization domain, suppose λ^(n+1) does not divide d and every prime divisor of d is associated to λ. Then d=λ^k u for a unit u and some k≤n.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumArithmetic.lean#L233-L268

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


































/-- If every prime divisor is associated to lam and lam^(n+1) does not
divide the correction, its only possibilities are unit multiples of
lam^k for k ≤ n. -/
theorem bounded_single_prime_correction {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {lam : R} (n : ℕ)
    {d : R} (hbound : ¬ lam^(n+1) ∣ d)
    (hsupport : ∀ q : R, Prime q → q ∣ d → Associated q lam) :
    ∃ k ≤ n, ∃ u : Rˣ, d = lam^k * (u : R) := by sorry





























































end FourCubes.Minimum
