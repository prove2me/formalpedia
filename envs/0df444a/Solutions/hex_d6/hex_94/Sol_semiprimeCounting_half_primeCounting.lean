-- Prove2me | solution 1 for semiprimeCounting_half_primeCounting
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:39.264464+00:00
-- url     : https://prove2.me/submissions/3d61e942-c19f-4a6a-ac2e-e56f18e29be8

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_5f.hex_49.Thm_semiprimeCounting_even

theorem solution (n : ℕ) :
    Nat.primeCounting (n / 2) ≤ semiprimeCounting n := by
  rw [← semiprimeCounting_even n]
  simp only [semiprimeCounting]
  refine Finset.card_le_card ?_
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩
