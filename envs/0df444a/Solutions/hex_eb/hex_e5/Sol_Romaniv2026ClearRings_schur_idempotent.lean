-- Prove2me | solution 1 for Romaniv2026ClearRings.schur_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:51:57.711581+00:00
-- url     : https://prove2.me/submissions/47b4ebf3-2438-4d8c-b2fa-5b913d2164a7

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings
open Matrix

theorem solution {R : Type} [Ring R] {E : R} (hE : IsIdempotentElem E) (w : R) :
    IsIdempotentElem ((1 + E * w) * (1 - E)) ∧
      (E ≠ 1 → (1 + E * w) * (1 - E) ≠ 0) ∧ (E ≠ 0 → (1 + E * w) * (1 - E) ≠ 1) := by
  have h : E * E = E := hE
  have h1 : (1 - E) * E = 0 := by rw [sub_mul, one_mul, h, sub_self]
  have h2 : E * (1 - E) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  have h3 : (1 - E) * (1 - E) = 1 - E := by rw [mul_sub, mul_one, h1, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · show ((1 + E * w) * (1 - E)) * ((1 + E * w) * (1 - E)) = (1 + E * w) * (1 - E)
    have : (1 - E) * (1 + E * w) = 1 - E := by
      rw [mul_add, mul_one, ← mul_assoc, h1, zero_mul, add_zero]
    calc ((1 + E * w) * (1 - E)) * ((1 + E * w) * (1 - E))
        = (1 + E * w) * (((1 - E) * (1 + E * w)) * (1 - E)) := by simp only [mul_assoc]
      _ = (1 + E * w) * (1 - E) := by rw [this, h3]
  · intro hne hP
    apply hne
    have : (1 - E) * ((1 + E * w) * (1 - E)) = 1 - E := by
      rw [← mul_assoc, show (1 - E) * (1 + E * w) = 1 - E by rw [mul_add, mul_one, ← mul_assoc, h1, zero_mul, add_zero], h3]
    rw [hP, mul_zero] at this
    exact (sub_eq_zero.mp this.symm).symm
  · intro hne hP
    apply hne
    have : ((1 + E * w) * (1 - E)) * E = 0 := by rw [mul_assoc, h1, mul_zero]
    rw [hP, one_mul] at this
    exact this
