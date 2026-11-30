-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.marked_pairs_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:49.396049+00:00
-- url     : https://prove2.me/submissions/d9e2897c-1ebf-4bfb-963a-390623cdcd83

import Mathlib
set_option autoImplicit false
theorem solution (A B Cs : Finset ℤ) :
    ((A ×ˢ B).filter (fun x => x.1 + x.2 ∈ Cs)).card =
      ∑ c ∈ Cs, (A.filter (fun a => c - a ∈ B)).card := by
  have hmaps : ∀ x ∈ (A ×ˢ B).filter (fun x => x.1 + x.2 ∈ Cs), x.1 + x.2 ∈ Cs :=
    fun x hx => (Finset.mem_filter.mp hx).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hx
    rw [Finset.mem_filter]
    refine ⟨hx.1.1.1, ?_⟩
    have : c - x.1 = x.2 := by rw [← hx.2]; ring
    rw [this]; exact hx.1.1.2
  · intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    exact Prod.ext hxy (by linarith [hx.2, hy.2])
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine ⟨(a, c - a), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨ha.1, ha.2⟩, by simpa using hc⟩, by ring⟩
