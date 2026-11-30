-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.restriction_conditioned_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:09:21.662495+00:00
-- url     : https://prove2.me/submissions/4260c2b5-3bf4-48a4-bcfe-4535c4f19d05

import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (q : ℕ) (C : Finset ℕ) (hqC : q ∉ C)
    (hCV : C ⊆ G.vertices) (b : ℕ → ℕ) (hb : ∀ v ∈ C, 1 + indegree G v ≤ b v) (η : ℝ)
    (hcond : Conditioned G q b η) :
    -- the restriction D|C: arcs with heads in C, external tails redirected to the root q
    let R : Network := ⟨insert q C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else q, e.head, e.capacity⟩)⟩
    -- every subset of C keeps its entering capacity ...
    (∀ X ⊆ C, cut R X = cut G X) ∧
    -- ... D|C inherits (3) at the same rate ...
    Conditioned R q b η ∧
    -- ... and has size at most 1 + b(C)
    R.size ≤ 1 + mass b C := by
  intro R
  obtain ⟨hcut, -, hsize⟩ := redirect_restriction G q C b hV hqC
  refine ⟨hcut, ?_, hsize hb⟩
  intro X hX
  have hXC : X ⊆ C := by
    intro x hx
    have := hX hx
    rw [mem_sdiff, mem_insert, mem_singleton] at this
    rcases this.1 with h | h
    · exact absurd h this.2
    · exact h
  rw [hcut X hXC]
  apply hcond X
  intro x hx
  rw [mem_sdiff, mem_singleton]
  exact ⟨hCV (hXC hx), fun h => hqC (h ▸ hXC hx)⟩
