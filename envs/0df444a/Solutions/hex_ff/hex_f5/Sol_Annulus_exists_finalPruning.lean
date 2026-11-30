-- Prove2me | solution 1 for Annulus.exists_finalPruning
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:43.441893+00:00
-- url     : https://prove2.me/submissions/db08aa9d-9028-4d66-a3ff-f72f9f298f36

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Theorems.hex_51.hex_73.Thm_Annulus_mem_removedSet

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
open Classical
namespace Annulus
theorem _root_.solution (P : ι → Plank) : ∃ pairs, IsFinalPruning P pairs := by
  suffices h : ∀ n : ℕ, ∀ pairs : Finset (ι × ι), IsPruning P pairs →
      (Finset.univ.filter fun k => k ∉ removedSet pairs).card ≤ n →
        ∃ pairs', IsFinalPruning P pairs' by
    exact h _ ∅ ⟨by simp, by simp⟩ le_rfl
  intro n
  induction n with
  | zero =>
    intro pairs hp hcard
    refine ⟨pairs, hp, fun i j hi _ _ => ?_⟩
    have : i ∈ Finset.univ.filter fun k => k ∉ removedSet pairs := by simp [hi]
    rw [Nat.le_zero, Finset.card_eq_zero] at hcard
    simp [hcard] at this
  | succ n ih =>
    intro pairs hp hcard
    by_cases hex : ∃ i j, i ∉ removedSet pairs ∧ j ∉ removedSet pairs ∧ IsRemovable P i j
    · obtain ⟨i, j, hi, hj, hr⟩ := hex
      apply ih (insert (i, j) pairs)
      · refine ⟨?_, ?_⟩
        · intro p hp'
          rw [Finset.mem_insert] at hp'
          rcases hp' with rfl | hp'
          · exact hr
          · exact hp.removable p hp'
        · rw [Finset.coe_insert]
          refine hp.disjoint.insert fun q hq _ => ?_
          rw [Set.disjoint_left]
          intro k hk1 hk2
          have hkq : k ∈ removedSet pairs := mem_removedSet.2 ⟨q, hq, by simpa using hk2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk1
          rcases hk1 with rfl | rfl
          · exact hi hkq
          · exact hj hkq
      · have hsub : (Finset.univ.filter fun k => k ∉ removedSet (insert (i, j) pairs)) ⊆
            (Finset.univ.filter fun k => k ∉ removedSet pairs).erase i := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro rfl
            exact hk (mem_removedSet.2 ⟨(k, j), Finset.mem_insert_self _ _, Or.inl rfl⟩)
          · intro hk'
            obtain ⟨p, hp', hkp⟩ := mem_removedSet.1 hk'
            exact hk (mem_removedSet.2 ⟨p, Finset.mem_insert_of_mem hp', hkp⟩)
        have hmem : i ∈ Finset.univ.filter fun k => k ∉ removedSet pairs := by simp [hi]
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem] at this
        omega
    · push_neg at hex
      exact ⟨pairs, hp, fun i j hi hj => hex i j hi hj⟩
end Annulus
