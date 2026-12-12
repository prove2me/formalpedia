-- Prove2me | solution 1 for QuditBH.mod_add_cancel_left
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T14:58:24.927535+00:00
-- url     : https://prove2.me/submissions/293010e9-22fb-48d5-9534-f933d86199d2

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (K u v1 v2 : Nat)
    (hv1 : v1 < K) (hv2 : v2 < K)
    (h : (u + v1) % K = (u + v2) % K) : v1 = v2 := by
  have hK : 0 < K := by omega
  rw [Nat.add_mod u v1, Nat.add_mod u v2, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at h
  have hq := Nat.mod_lt u hK
  generalize u % K = q at h hq
  have key : ∀ x, x < K → ((q + x) % K = q + x ∧ q + x < K) ∨ ((q + x) % K = q + x - K ∧ q + x ≥ K) := by
    intro x hx
    by_cases h' : q + x < K
    · left; exact ⟨Nat.mod_eq_of_lt h', h'⟩
    · right; refine ⟨?_, by omega⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rcases key v1 hv1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases key v2 hv2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
