-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_5_coset_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:47:41.512284+00:00
-- url     : https://prove2.me/submissions/a50e4b0b-54ca-4633-9464-e31639acae58

import Mathlib

set_option autoImplicit false

open Finset

theorem solution {α : Type} [DecidableEq α] {V : Finset α} (π : Finpartition V) :
    (π.parts.powerset.image (fun S => S.sup id)).card = 2 ^ π.parts.card ∧
    ((∀ C ∈ π.parts, C.card = 2) →
      2 * π.parts.card = V.card ∧
      (π.parts.powerset.image (fun S => S.sup id)).card = 2 ^ (V.card / 2)) := by
  have hne : ∀ C ∈ π.parts, C.Nonempty := fun C hC =>
    Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hC)
  have hmem : ∀ S : Finset (Finset α), ∀ y ∈ S.sup id, ∃ D ∈ S, y ∈ D := by
    intro S y hy
    simpa using (Finset.mem_sup.mp hy)
  -- unions of distinct subfamilies of blocks are distinct
  have hinj : Set.InjOn (fun S : Finset (Finset α) => S.sup id) (π.parts.powerset : Set _) := by
    intro S hS S' hS' heq
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hS'
    have half : ∀ S S' : Finset (Finset α), S ⊆ π.parts → S' ⊆ π.parts →
        S.sup id = S'.sup id → S ⊆ S' := by
      intro S S' hS hS' heq C hC
      obtain ⟨c, hc⟩ := hne C (hS hC)
      have hcS : c ∈ S.sup id := Finset.le_sup (f := id) hC hc
      rw [heq] at hcS
      obtain ⟨D, hD, hcD⟩ := hmem S' c hcS
      have hDC : D = C := by
        by_contra hDC
        exact Finset.disjoint_left.mp (π.disjoint (hS' hD) (hS hC) hDC) hcD hc
      rw [← hDC]; exact hD
    exact le_antisymm (half S S' hS hS' heq) (half S' S hS' hS heq.symm)
  have hcard : (π.parts.powerset.image (fun S => S.sup id)).card = 2 ^ π.parts.card := by
    rw [card_image_of_injOn hinj, card_powerset]
  refine ⟨hcard, fun h2 => ?_⟩
  have hsum : 2 * π.parts.card = V.card := by
    rw [← π.sum_card_parts, sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  refine ⟨hsum, ?_⟩
  rw [hcard, ← hsum, Nat.mul_div_cancel_left _ (by norm_num)]
