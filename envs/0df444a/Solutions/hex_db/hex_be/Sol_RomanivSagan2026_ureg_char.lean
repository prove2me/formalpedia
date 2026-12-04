-- Prove2me | solution 1 for RomanivSagan2026.ureg_char
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:58:06.627547+00:00
-- url     : https://prove2.me/submissions/49a30f4e-f920-47d0-b7a0-0cd7fccd562d

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

open RomanivSagan2026

theorem solution {R : Type*} [Ring R] (r : R) :
    IsUnitRegular r ↔ ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ r = e * u := by
  constructor
  · rintro ⟨v, hv, hr⟩
    refine ⟨r * v, ↑hv.unit⁻¹, ?_, (hv.unit⁻¹).isUnit, ?_⟩
    · show r * v * (r * v) = r * v
      rw [← mul_assoc, hr]
    · rw [mul_assoc, hv.mul_val_inv, mul_one]
  · rintro ⟨e, u, he, hu, rfl⟩
    refine ⟨↑hu.unit⁻¹, (hu.unit⁻¹).isUnit, ?_⟩
    rw [mul_assoc e u, hu.mul_val_inv, mul_one, ← mul_assoc e e u, he.eq]
