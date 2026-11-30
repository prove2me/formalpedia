-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.restriction_cut_and_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:26:12.271381+00:00
-- url     : https://prove2.me/submissions/a42bc72d-e41d-463d-b685-bf656c70ac54

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (q : V) (C : Finset V) (hq : q ∉ C) (b : V → ℕ)
    (hb : ∀ v ∈ C, 1 + (arcs.filter fun e => hd e = v).card ≤ b v) :
    (∀ X ⊆ C,
      ((arcs.filter fun e => hd e ∈ C).sum fun e =>
          if (if tl e ∈ C then tl e else q) ∉ X ∧ hd e ∈ X then c e else 0) =
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ∧
    C.card + 1 + (arcs.filter fun e => hd e ∈ C).card ≤ 1 + ∑ v ∈ C, b v := by
  constructor
  · intro X hX
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hh : hd e ∈ C
    · rw [if_pos hh]
      by_cases ht : tl e ∈ C
      · rw [if_pos ht]
      · rw [if_neg ht]
        have h1 : q ∉ X := fun h => hq (hX h)
        have h2 : tl e ∉ X := fun h => ht (hX h)
        simp [h1, h2]
    · rw [if_neg hh]
      have : hd e ∉ X := fun h => hh (hX h)
      simp [this]
  · have hfib : (arcs.filter fun e => hd e ∈ C).card =
        C.sum fun v => (arcs.filter fun e => hd e = v).card := by
      refine (card_eq_sum_card_fiberwise (f := hd) (t := C) (fun e he => (mem_filter.mp he).2)).trans ?_
      apply sum_congr rfl
      intro v hv
      congr 1; ext e; simp only [mem_filter]; constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hv⟩, h3⟩
    rw [hfib]
    have := sum_le_sum hb
    rw [sum_add_distrib] at this
    simp only [sum_const, smul_eq_mul, mul_one] at this
    omega
