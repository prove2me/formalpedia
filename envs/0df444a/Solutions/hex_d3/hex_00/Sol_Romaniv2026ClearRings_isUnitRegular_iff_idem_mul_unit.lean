-- Prove2me | solution 1 for Romaniv2026ClearRings.isUnitRegular_iff_idem_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:31:33.539847+00:00
-- url     : https://prove2.me/submissions/0ab97846-66ac-4ce9-8391-66524c862220

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings

open Matrix

theorem solution {R : Type} [Ring R] (r : R) :
    IsUnitRegular r ↔ ∃ e v : R, IsIdempotentElem e ∧ IsUnit v ∧ r = e * v := by
  constructor
  · rintro ⟨v, ⟨u, rfl⟩, h⟩
    refine ⟨r * (u : R), ((u⁻¹ : Rˣ) : R), ?_, Units.isUnit _, ?_⟩
    · show r * (u : R) * (r * (u : R)) = r * (u : R)
      calc r * (u : R) * (r * (u : R)) = (r * (u : R) * r) * (u : R) := by noncomm_ring
        _ = r * (u : R) := by rw [h]
    · rw [mul_assoc, Units.mul_inv, mul_one]
  · rintro ⟨e, v, he, ⟨u, rfl⟩, rfl⟩
    refine ⟨((u⁻¹ : Rˣ) : R), Units.isUnit _, ?_⟩
    calc e * (u : R) * ((u⁻¹ : Rˣ) : R) * (e * (u : R)) = e * ((u : R) * ((u⁻¹ : Rˣ) : R)) * e * (u : R) := by noncomm_ring
      _ = e * (u : R) := by rw [Units.mul_inv, mul_one, he.eq]


