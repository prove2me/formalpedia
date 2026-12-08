-- Prove2me | solution 1 for MindUpload.Distributed.recoverJobAssignment_iff_groupOutageCapacity
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:21:17.495396+00:00
-- url     : https://prove2.me/submissions/7833ddad-7131-417e-9474-e554674aa719

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

def availableInGroups {J G W : Type*} [Fintype G] [DecidableEq W]
    (eligible : J → G → Finset W) (failed : G → Finset W) (j : J) :
    Finset (Sigma fun _ : G => W) :=
  Finset.univ.sigma (fun g => eligible j g \ failed g)

theorem solution
    {J G W : Type*} [Finite J] [Fintype G]
    [DecidableEq J] [DecidableEq G] [DecidableEq W]
    (eligible : J → G → Finset W) (budget : G → ℕ) :
    (∀ failed : G → Finset W, (∀ g, (failed g).card ≤ budget g) →
      ∃ assign : J → Sigma (fun _ : G => W),
        Function.Injective assign ∧ ∀ j, assign j ∈ availableInGroups eligible failed j) ↔
    ∀ S : Finset J, S.card ≤ ∑ g : G, ((S.biUnion (fun j => eligible j g)).card - budget g) := by
  -- The union over `s` of the available sets is a sigma over groups.
  have hbi : ∀ (s : Finset J) (failed : G → Finset W),
      (s.biUnion (fun j => availableInGroups eligible failed j)) =
        Finset.univ.sigma (fun g => (s.biUnion (fun j => eligible j g)) \ failed g) := by
    intro s failed
    ext ⟨g, w⟩
    simp only [Finset.mem_biUnion, availableInGroups, Finset.mem_sigma,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨⟨j, hj, h1⟩, h2⟩
    · rintro ⟨⟨j, hj, h1⟩, h2⟩
      exact ⟨j, hj, h1, h2⟩
  constructor
  · -- Forward: delete as much as possible from the neighbourhood of `S` in each group.
    intro h S
    classical
    set N : G → Finset W := fun g => S.biUnion (fun j => eligible j g) with hN
    have hex : ∀ g : G, ∃ t : Finset W, t ⊆ N g ∧ t.card = min (budget g) (N g).card := by
      intro g
      exact Finset.exists_subset_card_eq (min_le_right _ _)
    choose failed hsub hcard using hex
    obtain ⟨assign, hinj, hmem⟩ := h failed (fun g => by rw [hcard g]; exact min_le_left _ _)
    have hle1 : S.card ≤ (S.biUnion (fun j => availableInGroups eligible failed j)).card := by
      rw [← Finset.card_image_of_injective S hinj]
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨j, hj, hmem j⟩
    rw [hbi S failed, Finset.card_sigma] at hle1
    refine le_trans hle1 ?_
    apply Finset.sum_le_sum
    intro g _
    have h1 : ((N g) \ failed g).card = (N g).card - (failed g).card :=
      Finset.card_sdiff_of_subset (hsub g)
    rw [h1, hcard g]
    have : (N g).card - min (budget g) (N g).card = (N g).card - budget g := by omega
    rw [this]
  · -- Reverse: Hall's condition from the capacity inequalities.
    intro h failed hfail
    rw [← Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun j => availableInGroups eligible failed j)]
    intro s
    rw [hbi s failed, Finset.card_sigma]
    refine le_trans (h s) ?_
    apply Finset.sum_le_sum
    intro g _
    have h1 : (s.biUnion (fun j => eligible j g)).card - budget g ≤
        ((s.biUnion (fun j => eligible j g)) \ failed g).card := by
      have h2 := Finset.le_card_sdiff (failed g) (s.biUnion (fun j => eligible j g))
      have h3 := hfail g
      omega
    exact h1
