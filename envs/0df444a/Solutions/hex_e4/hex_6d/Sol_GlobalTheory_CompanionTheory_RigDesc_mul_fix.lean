-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RigDesc.mul_fix
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T06:28:42.052197+00:00
-- url     : https://prove2.me/submissions/cb00d6dd-b0b3-4fff-ba64-e2b61e5346f6

import Mathlib.Tactic.Group

set_option autoImplicit false

theorem solution {G : Type*} [CommGroup G] (x y t : G) : (x * y⁻¹ * t) * x⁻¹ = t * y⁻¹ := by
  calc
    (x * y⁻¹ * t) * x⁻¹ = (x * x⁻¹) * (t * y⁻¹) := by ac_rfl
    _ = t * y⁻¹ := by simp
