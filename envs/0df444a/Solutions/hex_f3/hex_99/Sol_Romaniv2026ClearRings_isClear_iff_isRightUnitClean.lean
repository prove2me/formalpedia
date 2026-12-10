-- Prove2me | solution 1 for Romaniv2026ClearRings.isClear_iff_isRightUnitClean
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:32:10.159781+00:00
-- url     : https://prove2.me/submissions/17ebcc43-ba8d-4cf4-a9ce-4e8f5b3a3ff4

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings

open Matrix

theorem solution {R : Type} [Ring R] (a : R) :
    IsClear a ↔ IsRightUnitClean a := by
  have key : ∀ r : R, IsUnitRegular r ↔ ∃ f w : R, IsIdempotentElem f ∧ IsUnit w ∧ r = w * f := by
    intro r
    constructor
    · rintro ⟨v, ⟨u, rfl⟩, h⟩
      refine ⟨(u : R) * r, ((u⁻¹ : Rˣ) : R), ?_, Units.isUnit _, ?_⟩
      · show (u : R) * r * ((u : R) * r) = (u : R) * r
        calc (u : R) * r * ((u : R) * r) = (u : R) * (r * (u : R) * r) := by noncomm_ring
          _ = (u : R) * r := by rw [h]
      · rw [← mul_assoc, Units.inv_mul, one_mul]
    · rintro ⟨f, w, hf, ⟨u, rfl⟩, rfl⟩
      refine ⟨((u⁻¹ : Rˣ) : R), Units.isUnit _, ?_⟩
      calc (u : R) * f * ((u⁻¹ : Rˣ) : R) * ((u : R) * f) = (u : R) * f * (((u⁻¹ : Rˣ) : R) * (u : R)) * f := by noncomm_ring
        _ = (u : R) * f := by rw [Units.inv_mul, mul_one, mul_assoc, hf.eq]
  constructor
  · rintro ⟨r, u, hr, hu, rfl⟩
    obtain ⟨f, w, hf, hw, rfl⟩ := (key r).1 hr
    exact ⟨f, u, w, hf, hu, hw, rfl⟩
  · rintro ⟨f, u, w, hf, hu, hw, rfl⟩
    exact ⟨w * f, u, (key _).2 ⟨f, w, hf, hw, rfl⟩, hu, rfl⟩


