-- Prove2me | solution 1 for Young.Hybrid.conductor_prodChar_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:47.814804+00:00
-- url     : https://prove2.me/submissions/f88be451-55e6-4c87-a1ac-bd33d5b29497

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Mathlib

/-!
# Products of primitive characters to coprime moduli

For `χ` primitive mod `q` and `ψ` primitive mod `p` with `(q, p) = 1`, the character
`prodChar χ ψ` mod `qp` takes the values `χ(n) ψ(n)`, is primitive (`isPrimitive_prodChar`),
and determines `χ` and `ψ` (`prodChar_injective_left`).  Also: there are at least `p - 2`
primitive characters mod a prime `p` (`card_primitive_prime_ge`).
-/

open Finset

namespace Young.Hybrid























end Young.Hybrid



open Finset
open Young
open Young.Hybrid

theorem solution {q p : ℕ} [NeZero q] [NeZero p] (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) :
    χ.conductor ∣ (prodChar χ ψ).conductor.lcm ψ.conductor := by
  have : NeZero (q * p) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne p)⟩
  have e : DirichletCharacter.changeLevel (dvd_mul_right q p) χ =
      prodChar χ ψ * (DirichletCharacter.changeLevel (dvd_mul_left p q) ψ)⁻¹ := by
    rw [prodChar, mul_inv_cancel_right]
  have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (prodChar χ ψ)
    (DirichletCharacter.changeLevel (dvd_mul_left p q) ψ)⁻¹
  rw [← e, DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_inv,
    DirichletCharacter.conductor_changeLevel] at h
  exact h
