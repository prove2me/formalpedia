-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.preprocessing_preserves_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:57:37.56913+00:00
-- url     : https://prove2.me/submissions/7d83b8bd-39ff-497f-ac19-0645bb8eb994

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (r : V) :
    -- discarding loops, zero-capacity arcs and arcs entering r preserves every rooted cut value
    (∀ X : Finset V, r ∉ X →
      ((arcs.filter fun e => tl e ≠ hd e ∧ c e ≠ 0 ∧ hd e ≠ r).sum fun e =>
          if tl e ∉ X ∧ hd e ∈ X then c e else 0) =
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ∧
    -- merging parallel arcs (same ordered endpoints) preserves every cut value
    (∀ X : Finset V,
      ((arcs.image fun e => (tl e, hd e)).sum fun p =>
          if p.1 ∉ X ∧ p.2 ∈ X then
            (arcs.filter fun e => (tl e, hd e) = p).sum c else 0) =
        arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) ∧
    -- a set closed under positive-arc predecessors (e.g. the vertices unreachable from r)
    -- has entering capacity zero
    (∀ Z : Finset V, (∀ e ∈ arcs, hd e ∈ Z → 0 < c e → tl e ∈ Z) →
      (arcs.sum fun e => if tl e ∉ Z ∧ hd e ∈ Z then c e else 0) = 0) := by
  refine ⟨fun X hr => ?_, fun X => ?_, fun Z hZ => ?_⟩
  · rw [sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h1 : tl e = hd e
    · simp [h1]
    · by_cases h2 : c e = 0
      · simp [h2]
      · by_cases h3 : hd e = r
        · simp [h3, hr]
        · simp [h1, h2, h3]
  · rw [← sum_fiberwise_of_maps_to (g := fun e => (tl e, hd e))
      (fun e he => mem_image_of_mem _ he)]
    apply sum_congr rfl
    intro p _
    split_ifs with h
    · apply sum_congr rfl
      intro e he
      rw [mem_filter] at he
      obtain ⟨_, rfl⟩ := he
      rw [if_pos h]
    · symm
      apply sum_eq_zero
      intro e he
      rw [mem_filter] at he
      obtain ⟨_, rfl⟩ := he
      rw [if_neg h]
  · apply sum_eq_zero
    intro e he
    split_ifs with h
    · have h0 := hc e he
      rcases h0.lt_or_eq with hpos | hzero
      · exact absurd (hZ e he h.2 hpos) h.1
      · exact hzero.symm
    · rfl
