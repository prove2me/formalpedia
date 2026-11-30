-- Prove2me | solution 1 for PvsNP.packed_prefix_has_small_neighborhood
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:48:07.287437+00:00
-- url     : https://prove2.me/submissions/545d3a2c-8bd0-4fee-a2d3-25df05d54a1f

import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

/-- Among separated prefixes, some prefix has no more than the average
number of nearby members of the fixed family. The reference family can retain
multiplicities through distinct identifiers that have the same prefix. -/
theorem solution {Position Candidate : Type}
    [Fintype Position] [DecidableEq Position]
    (prefixes : Finset (Position → Bool)) (candidates : Finset Candidate)
    (view : Candidate → Position → Bool) (radius : ℕ)
    (nonempty : prefixes.Nonempty)
    (separated : ∀ a ∈ prefixes, ∀ b ∈ prefixes, a ≠ b → 2 * radius < hammingDist a b) :
    ∃ a ∈ prefixes, prefixes.card *
      (candidates.filter fun c => hammingDist a (view c) ≤ radius).card ≤ candidates.card := by
  classical
  let nearby (a : Position → Bool) := candidates.filter fun c => hammingDist a (view c) ≤ radius
  have disjoint : (↑prefixes : Set (Position → Bool)).PairwiseDisjoint nearby := by
    intro a ha b hb different
    apply Finset.disjoint_left.mpr
    intro c hac hbc
    have left := (Finset.mem_filter.mp hac).2
    have right := (Finset.mem_filter.mp hbc).2
    have triangle := hammingDist_triangle_right a b (view c)
    have distance := separated a ha b hb different
    omega
  have bounded : (∑ a ∈ prefixes, (nearby a).card) ≤ candidates.card := by
    rw [← Finset.card_biUnion disjoint]
    exact Finset.card_le_card (by
      intro c hc
      obtain ⟨a, _, close⟩ := Finset.mem_biUnion.mp hc
      exact (Finset.mem_filter.mp close).1)
  obtain ⟨a, ha, minimum⟩ :=
    Finset.exists_min_image prefixes (fun a => (nearby a).card) nonempty
  refine ⟨a, ha, le_trans ?_ bounded⟩
  calc
    prefixes.card * (nearby a).card = ∑ _b ∈ prefixes, (nearby a).card := by simp
    _ ≤ ∑ b ∈ prefixes, (nearby b).card := Finset.sum_le_sum fun b hb => minimum b hb
