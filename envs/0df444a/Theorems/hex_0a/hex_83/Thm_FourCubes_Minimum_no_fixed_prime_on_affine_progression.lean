-- Prove2me | Theorems.hex_0a.hex_83.Thm_FourCubes_Minimum_no_fixed_prime_on_affine_progression
-- name    : FourCubes.Minimum.no_fixed_prime_on_affine_progression
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T20:46:10.059351+00:00
-- url     : https://prove2.me/theorems/0a839382-3742-581b-93c6-5efa17b7be17
-- title:
--   No fixed common prime divisor on a chosen progression
-- statement:
--   Let H be a family of integral multivariate polynomials. At a point s₀ assume that for each prime p some H_j(s₀) is not divisible by p. Let r be a residue vector and M an integer such that the analogous condition holds at r for all p dividing M. For each prime p there exist t and j with H_j(r+Mt) not divisible by p.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumInverse.lean#L42-L73

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false

/-! The integral-preimage obstruction in Section 4, once the residue
witnesses at the poles have been constructed. -/
namespace FourCubes.Minimum





/-- The affine progression assembled to exclude poles has no fixed
common prime divisor. At primes of its modulus use the prescribed value.
At other primes the progression reaches the residue of the base point. -/
theorem no_fixed_prime_on_affine_progression {σ ι : Type*}
    (H : ι → MvPolynomial σ ℤ) (s₀ r : σ → ℤ) (M : ℤ)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval s₀)
    (hresidue : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ M → ∃ j, ¬ (p : ℤ) ∣ (H j).eval r) :
    ∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + M*t i) := by sorry









end FourCubes.Minimum
