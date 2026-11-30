-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.target_pairs_light
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:24:59.975254+00:00
-- url     : https://prove2.me/submissions/b372ac13-1acd-4d59-8500-b89bf3a6c9b9

import Mathlib
set_option autoImplicit false
theorem solution (P : Finset (ℤ × ℤ)) (Cs : Finset ℤ) (c : ℤ) (θ : ℕ)
    (hlight : c ∉ Cs → (P.filter (fun x => x.1 + x.2 = c)).card ≤ θ) :
    ((P.filter (fun x => x.1 + x.2 ∉ Cs)).filter (fun x => x.1 + x.2 = c)).card ≤ θ := by
  by_cases hc : c ∈ Cs
  · have hemp : (P.filter (fun x => x.1 + x.2 ∉ Cs)).filter (fun x => x.1 + x.2 = c) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro h1 hxc
      exact h1.2 (hxc ▸ hc)
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · refine le_trans (Finset.card_le_card ?_) (hlight hc)
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
