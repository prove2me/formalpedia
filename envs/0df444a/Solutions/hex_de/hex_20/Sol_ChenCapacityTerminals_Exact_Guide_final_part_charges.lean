-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.final_part_charges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:10:59.431423+00:00
-- url     : https://prove2.me/submissions/3eca5533-3d9f-42b4-aedd-8ed98339e630

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V : Type} [DecidableEq V] (c : V → V → ℝ) (hc : ∀ u v, 0 ≤ c u v) (τ : ℝ)
    (parts : Finset (Finset V)) (hdisj : (parts : Set (Finset V)).PairwiseDisjoint id)
    (wit : Finset V → V) :
    -- a witness sending more than τ into a constituent A ⊆ Q sends more than τ into Q
    (∀ Q A : Finset V, A ⊆ Q → τ < A.sum (fun v => c (wit Q) v) →
      τ < Q.sum (fun v => c (wit Q) v)) ∧
    -- the charged arcs (wit Q, v), v ∈ Q, of distinct final parts are disjoint:
    -- the head determines the unique target part
    (∀ Q ∈ parts, ∀ Q' ∈ parts, Q ≠ Q' →
      Disjoint (Q.image fun v => (wit Q, v)) (Q'.image fun v => (wit Q', v))) := by
  refine ⟨fun Q A hAQ h => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · exact lt_of_lt_of_le h (sum_le_sum_of_subset_of_nonneg hAQ (fun v _ _ => hc _ _))
  · rw [disjoint_left]
    intro p hp hp'
    simp only [mem_image] at hp hp'
    obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨v', hv', he⟩ := hp'
    simp only [Prod.mk.injEq] at he
    rw [he.2] at hv'
    exact disjoint_left.mp (hdisj hQ hQ' hne) hv hv'
