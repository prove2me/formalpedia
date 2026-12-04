-- Prove2me | solution 2 for LefebvreLemmas.comb_exists_lattice_midpoint
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:37:10.394488+00:00
-- url     : https://prove2.me/submissions/a5c8c8fc-9f7f-4b1b-bf46-a29a750b76b8

import Mathlib

set_option autoImplicit false

theorem solution (d : ℕ) (p : Fin (2 ^ d + 1) → (Fin d → ℤ)) :
    ∃ i j, i ≠ j ∧ ∀ k, 2 ∣ p i k + p j k := by
  have hc : Fintype.card (Fin d → ZMod 2) < Fintype.card (Fin (2 ^ d + 1)) := by
    simp [ZMod.card]
  obtain ⟨i, j, hij, h⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i k => ((p i k : ℤ) : ZMod 2)) hc
  refine ⟨i, j, hij, fun k => ?_⟩
  have hk := congrFun h k
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hk
  push_cast at hk
  omega
