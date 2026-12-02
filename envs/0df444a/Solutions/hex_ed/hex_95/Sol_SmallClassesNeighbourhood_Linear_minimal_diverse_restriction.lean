-- Prove2me | solution 1 for SmallClassesNeighbourhood.Linear.minimal_diverse_restriction
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:20.637761+00:00
-- url     : https://prove2.me/submissions/555242dd-7b3c-4104-a3ce-b4d902e3a51c

import Definitions.hex_d5.hex_88.Def_SmallClassesNeighbourhood_Linear_graphBasics

set_option autoImplicit false

open SmallClassesNeighbourhood.Linear

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (C : ℕ) (hC : 0 < C) (F : SimpleGraph V) (A B : Finset V)
    (hparts : Bipartition F A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hdiv : Diverse F A B) (hsize : C * A.card ≤ B.card) :
    ∃ A' B' : Finset V, A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      MinimallyDiverse F A' B' ∧ B'.card = C * A'.card := by
  classical
  have htrA : (traces F A B).card = B.card := Finset.card_image_iff.mpr hdiv
  have hex : ∃ k : ℕ, ∃ U : Finset V, U ⊆ A ∧ U.Nonempty ∧
      C * U.card ≤ (traces F U B).card ∧ U.card = k :=
    ⟨A.card, A, Finset.Subset.refl _, hA, by simpa only [htrA] using hsize, rfl⟩
  obtain ⟨U, hUA, hU, hlarge, hUk⟩ := Nat.find_spec hex
  have hminimal (W : Finset V) (hW : W.Nonempty) (hWU : W ⊂ U) :
      (traces F W B).card < C * W.card := by
    by_contra hn
    have hgood : C * W.card ≤ (traces F W B).card := le_of_not_gt hn
    have hmin : U.card ≤ W.card := by
      rw [hUk]
      exact Nat.find_min' hex ⟨W, (Finset.Subset.trans (Finset.ssubset_iff_subset_ne.mp hWU).1 hUA),
        hW, hgood, rfl⟩
    exact (Nat.not_le_of_lt (Finset.card_lt_card hWU)) hmin
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hlarge
  have hsurj : Set.SurjOn (trace F U) (B : Set V) (T : Set (Finset V)) := by
    intro t ht
    obtain ⟨b, hb, hbt⟩ := Finset.mem_image.mp (hT ht)
    exact ⟨b, hb, hbt⟩
  obtain ⟨B', hB'B, hinj, himage⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (B : Set V) T hsurj
  have hBcard : B'.card = C * U.card := by
    have hh := Finset.card_image_iff.mpr hinj
    exact hh.symm.trans ((congrArg Finset.card himage).trans hTcard)
  have hB' : B'.Nonempty := by
    apply Finset.card_pos.mp
    rw [hBcard]
    exact Nat.mul_pos hC hU.card_pos
  refine ⟨U, B', hUA, hB'B, hU, hB', ⟨hU, hinj, ?_⟩, hBcard⟩
  intro W hW hWU
  have hmon : (traces F W B').card ≤ (traces F W B).card := by
    exact Finset.card_le_card (Finset.image_subset_image hB'B)
  have hlt : (traces F W B').card < C * W.card := hmon.trans_lt (hminimal W hW hWU)
  have hu0 : (U.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hU.card_pos
  rw [hBcard, Nat.cast_mul, mul_div_cancel_right₀ _ hu0]
  exact_mod_cast hlt

