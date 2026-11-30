-- Prove2me | solution 1 for PvsNP.addressed_slot_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T19:07:26.2588+00:00
-- url     : https://prove2.me/submissions/97ca53db-7377-4163-8267-e7aebac68bd2

import Mathlib

set_option autoImplicit false

theorem solution {N D : ℕ} (slots : Finset (Fin N))
    (baseAddr altAddr : Fin N ≃ Fin N) (baseVal altVal : Fin N → Bool)
    (outsideAddr : ∀ i ∉ slots, baseAddr i = altAddr i)
    (outsideVal : ∀ i ∉ slots, baseVal (baseAddr i) = altVal (altAddr i))
    (distance : baseVal ≠ altVal → D ≤ (Finset.univ.filter (fun i => baseVal i ≠ altVal i)).card)
    (small : slots.card < D) :
    baseVal = altVal ∧ slots.image baseAddr = slots.image altAddr := by
  have address_image (f g : Fin N ≃ Fin N) (agree : ∀ i ∉ slots, f i = g i) :
      slots.image f ⊆ slots.image g := by
    intro x mem
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp mem
    have inverse_mem : g.symm (f i) ∈ slots := by
      by_contra absent
      have equal := agree (g.symm (f i)) absent
      rw [Equiv.apply_symm_apply] at equal
      have back : g.symm (f i) = i := f.injective equal
      exact absent (by rwa [back])
    exact Finset.mem_image.mpr ⟨g.symm (f i), inverse_mem, g.apply_symm_apply _⟩
  refine ⟨?_, Finset.Subset.antisymm (address_image baseAddr altAddr outsideAddr)
    (address_image altAddr baseAddr (fun i hi => (outsideAddr i hi).symm))⟩
  by_contra differ
  have supported :
      (Finset.univ.filter (fun i => baseVal i ≠ altVal i)) ⊆ slots.image baseAddr := by
    intro x mem
    have changed := (Finset.mem_filter.mp mem).2
    have inverse_mem : baseAddr.symm x ∈ slots := by
      by_contra absent
      have addresses := outsideAddr (baseAddr.symm x) absent
      have values := outsideVal (baseAddr.symm x) absent
      rw [← addresses, Equiv.apply_symm_apply] at values
      exact changed values
    exact Finset.mem_image.mpr ⟨baseAddr.symm x, inverse_mem, baseAddr.apply_symm_apply _⟩
  have bound := (distance differ).trans ((Finset.card_le_card supported).trans Finset.card_image_le)
  exact (Nat.not_lt_of_ge bound) small
