-- Prove2me | solution 1 for PvsNP.disjoint_change_distance
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:09:51.61921+00:00
-- url     : https://prove2.me/submissions/46d227cd-f981-4dc9-a2df-6a5ceec933e1

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

set_option autoImplicit false

private theorem directions_hit_at_most_queries {Direction Position : Type}
    [DecidableEq Position] (directions : Finset Direction)
    (support : Direction → Finset Position) (queries : Finset Position)
    (separate : ∀ a ∈ directions, ∀ b ∈ directions, a ≠ b →
      Disjoint (support a) (support b)) :
    (directions.filter fun a => ¬Disjoint (support a) queries).card ≤ queries.card := by
  classical
  let hits := directions.filter fun a => ¬Disjoint (support a) queries
  have locate (a : hits) : ∃ i, i ∈ support a.val ∧ i ∈ queries := by
    by_contra absent
    apply (Finset.mem_filter.mp a.property).2
    exact Finset.disjoint_left.mpr (fun i hp hq => absent ⟨i, hp, hq⟩)
  let pick (a : hits) : queries := ⟨Classical.choose (locate a), (Classical.choose_spec (locate a)).2⟩
  have unique : Function.Injective pick := by
    intro a b same
    apply Subtype.ext
    by_contra distinct
    have conflict := separate a.val (Finset.mem_filter.mp a.property).1
      b.val (Finset.mem_filter.mp b.property).1 distinct
    have inA : (pick a).val ∈ support a.val := (Classical.choose_spec (locate a)).1
    have inB : (pick b).val ∈ support b.val := (Classical.choose_spec (locate b)).1
    exact Finset.disjoint_left.mp conflict inA ((congrArg Subtype.val same).symm ▸ inB)
  simpa only [Fintype.card_coe, hits] using Fintype.card_le_of_injective pick unique

/-- For disjoint changes, shared queries can account for at most one change
per queried position, and output-specific queries pay for the remaining
distance guarantees. -/
theorem solution {Direction Position Output : Type}
    [DecidableEq Position] [DecidableEq Output]
    (directions : Finset Direction) (outputs : Finset Output)
    (support : Direction → Finset Position) (shared : Finset Position)
    (localReads : Output → Finset Position) (changes : Direction → Output → Bool)
    (distance : ℕ)
    (separate : ∀ a ∈ directions, ∀ b ∈ directions, a ≠ b →
      Disjoint (support a) (support b))
    (covered : ∀ a ∈ directions, ∀ j ∈ outputs, changes a j = true →
      ¬Disjoint (support a) (shared ∪ localReads j))
    (far : ∀ a ∈ directions, distance ≤ (outputs.filter fun j => changes a j = true).card) :
    directions.card * distance ≤ shared.card * distance + ∑ j ∈ outputs, (localReads j).card := by
  classical
  let clean := directions.filter fun a => Disjoint (support a) shared
  let dirty := directions.filter fun a => ¬Disjoint (support a) shared
  have dirtyBound : dirty.card ≤ shared.card :=
    directions_hit_at_most_queries directions support shared separate
  have split : directions.card = dirty.card + clean.card := by
    simpa only [dirty, clean, add_comm] using
      (Finset.card_filter_add_card_filter_not (s := directions)
        (p := fun a => Disjoint (support a) shared)).symm
  have cleanBound : clean.card * distance ≤ ∑ j ∈ outputs, (localReads j).card := by
    have localCount (j : Output) (hj : j ∈ outputs) :
        (clean.filter fun a => changes a j = true).card ≤ (localReads j).card := by
      refine le_trans (Finset.card_le_card ?_)
        (directions_hit_at_most_queries clean support (localReads j) ?_)
      · intro a ha
        obtain ⟨cleanMem, changed⟩ := Finset.mem_filter.mp ha
        obtain ⟨inputMem, noShared⟩ := Finset.mem_filter.mp cleanMem
        exact Finset.mem_filter.mpr ⟨cleanMem, fun noLocal =>
          covered a inputMem j hj changed (disjoint_sup_right.mpr ⟨noShared, noLocal⟩)⟩
      · intro a ha b hb distinct
        exact separate a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 distinct
    calc
      clean.card * distance = ∑ a ∈ clean, distance := by simp
      _ ≤ ∑ a ∈ clean, (outputs.filter fun j => changes a j = true).card :=
        Finset.sum_le_sum (fun a ha => far a (Finset.mem_filter.mp ha).1)
      _ = ∑ j ∈ outputs, (clean.filter fun a => changes a j = true).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum localCount
  rw [split, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ dirtyBound) cleanBound
