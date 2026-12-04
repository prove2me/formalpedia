-- Prove2me | solution 2 for LefebvreLemmas.alg_unique_involution_central
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:44:38.106683+00:00
-- url     : https://prove2.me/submissions/c7696916-a20b-4526-bce5-24c5acde76d6

import Mathlib

set_option autoImplicit false

theorem solution {G : Type*} [Group G] (t : G) (ht : orderOf t = 2)
    (huniq : ∀ s : G, orderOf s = 2 → s = t) (g : G) : g * t = t * g := by
  have hc : orderOf (g * t * g⁻¹) = 2 := by
    have : g * t * g⁻¹ = MulAut.conj g t := rfl
    rw [this, MulEquiv.orderOf_eq]
    exact ht
  have h := huniq _ hc
  calc g * t = g * t * g⁻¹ * g := by group
    _ = t * g := by rw [h]
