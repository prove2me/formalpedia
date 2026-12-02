-- Prove2me | solution 1 for Thm_L0_CM_ConductorInclusion_solution
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:50:56.736245+00:00
-- url     : https://prove2.me/submissions/053678ea-7194-4287-803a-65746bf99e90

import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Set.Basic
set_option autoImplicit false

theorem solution {R : Type*} [CommRing R]
    (S₁_carrier S₂_carrier : Set R)
    (h : S₂_carrier ⊆ S₁_carrier) :
    ∀ x ∈ S₂_carrier, x ∈ S₁_carrier := by
  intro x hx
  exact h hx
