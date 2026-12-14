-- Prove2me | solution 1 for FourCubes.Minimum.scaled_inverse_of_rational_representation
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:47:26.596404+00:00
-- url     : https://prove2.me/submissions/bb0c2774-5cc6-4984-9479-00cd9027da69

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

set_option autoImplicit false


section

namespace FourCubes.Minimum

open Polynomial



/-- Clearing the rational coefficients of an inverse representation
produces a scaled inverse over the integers. -/
theorem _root_.solution {K : Type*} [Field K] [CharZero K]
    [Algebra ℚ K] [IsScalarTower ℤ ℚ K]
    (alpha z : K) (rep : ℚ[X]) (hr : z * aeval alpha rep = 1) :
    ∃ (inv : ℤ[X]) (n : ℤ), n ≠ 0 ∧ z * aeval alpha inv = (n : K) := by
  let M := nonZeroDivisors ℤ
  let inv := IsLocalization.integerNormalization M rep
  obtain ⟨n, hn, he⟩ := IsLocalization.integerNormalization_spec M rep
  refine ⟨inv, n, ?_, ?_⟩
  · exact nonZeroDivisors.ne_zero hn
  have hs := congrArg (fun p : ℚ[X] => aeval alpha p) he
  change aeval alpha (inv.map (algebraMap ℤ ℚ)) = aeval alpha (n • rep) at hs
  have hl : aeval alpha (inv.map (algebraMap ℤ ℚ)) = aeval alpha inv := by
    simp only [aeval_def, eval₂_map]
    rw [IsScalarTower.algebraMap_eq ℤ ℚ K]
  have hright : aeval alpha (n • rep) = (n : K) * aeval alpha rep := by
    rw [map_zsmul, zsmul_eq_mul]
  rw [hl, hright] at hs
  rw [hs, ← mul_left_comm, hr, mul_one]

end FourCubes.Minimum

end
