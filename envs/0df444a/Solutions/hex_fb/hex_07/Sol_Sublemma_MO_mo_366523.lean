-- Prove2me | solution 1 for Sublemma.MO.mo_366523
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:01.934131+00:00
-- url     : https://prove2.me/submissions/a6e6c82b-4ffe-4411-9dfa-4ccd25176739

import Mathlib.Topology.Constructions
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib

set_option autoImplicit false

theorem solution :
    (SecondCountableTopology (CofiniteTopology ℕ) ∧ CompactSpace (CofiniteTopology ℕ) ∧
        ConnectedSpace (CofiniteTopology ℕ)) ∧
      (SecondCountableTopology (ℕ → CofiniteTopology ℕ) ∧
        CompactSpace (ℕ → CofiniteTopology ℕ) ∧ ConnectedSpace (ℕ → CofiniteTopology ℕ)) := by
  have h1 : SecondCountableTopology (CofiniteTopology ℕ) := by
    refine ⟨⟨{s | s = ∅} ∪ Set.range (fun F : Finset ℕ => CofiniteTopology.of '' ((F : Set ℕ)ᶜ)), ?_, ?_⟩⟩
    · exact (Set.countable_singleton _).union (Set.countable_range _)
    · apply le_antisymm
      · apply TopologicalSpace.le_generateFrom_iff_subset_isOpen.2
        rintro s (rfl | ⟨F, rfl⟩)
        · exact (isOpen_empty : IsOpen (∅ : Set (CofiniteTopology ℕ)))
        · show IsOpen (CofiniteTopology.of '' ((F : Set ℕ)ᶜ))
          rw [CofiniteTopology.isOpen_iff']
          right
          have : (CofiniteTopology.of '' ((F : Set ℕ)ᶜ))ᶜ = CofiniteTopology.of '' (F : Set ℕ) := by
            rw [← Set.image_compl_eq CofiniteTopology.of.bijective, compl_compl]
          rw [this]
          exact F.finite_toSet.image _
      · intro s hs
        have hs' : IsOpen s := hs
        rw [CofiniteTopology.isOpen_iff'] at hs'
        rcases hs' with rfl | hs'
        · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl rfl)
        · have hf : (CofiniteTopology.of.symm '' sᶜ).Finite := hs'.image _
          have : s = CofiniteTopology.of '' ((hf.toFinset : Set ℕ)ᶜ) := by
            rw [Set.Finite.coe_toFinset, ← Set.image_compl_eq CofiniteTopology.of.symm.bijective,
              compl_compl]
            ext x
            simp
          rw [this]
          exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨_, rfl⟩)
  have h2 : CompactSpace (CofiniteTopology ℕ) := inferInstance
  have h3 : ConnectedSpace (CofiniteTopology ℕ) := inferInstance
  exact ⟨⟨h1, h2, h3⟩, inferInstance, inferInstance, inferInstance⟩
