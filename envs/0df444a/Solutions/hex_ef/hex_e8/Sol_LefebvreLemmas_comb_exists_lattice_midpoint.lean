-- Prove2me | solution 1 for LefebvreLemmas.comb_exists_lattice_midpoint
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:24:37.595484+00:00
-- url     : https://prove2.me/submissions/49d2e3c1-4587-4b27-9d46-4aa278312dde

import Mathlib

set_option autoImplicit false
theorem solution (d : ℕ) (p : Fin (2 ^ d + 1) → (Fin d → ℤ)) :
    ∃ i j, i ≠ j ∧ ∀ k, 2 ∣ p i k + p j k := by
  let f : Fin (2^d+1) → (Fin d → Fin 2) := fun i k => ⟨(p i k % 2).toNat, by
    have h₁ := Int.emod_nonneg (p i k) (by decide : (2:ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos (p i k) (by decide : (0:ℤ) < 2)
    omega⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [Fintype.card_fun])
  refine ⟨i,j,hij,fun k => ?_⟩
  have h := congrArg Fin.val (congrFun he k)
  change (p i k % 2).toNat = (p j k % 2).toNat at h
  omega
