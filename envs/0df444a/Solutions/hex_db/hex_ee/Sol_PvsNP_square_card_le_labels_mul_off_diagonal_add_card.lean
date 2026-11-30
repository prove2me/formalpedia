-- Prove2me | solution 1 for PvsNP.square_card_le_labels_mul_off_diagonal_add_card
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:36:20.229984+00:00
-- url     : https://prove2.me/submissions/7a43b157-2817-4887-8faf-98b430fb5add

import Mathlib

set_option autoImplicit false

theorem solution {Item Label : Type*}
    [DecidableEq Item] [DecidableEq Label] [Fintype Label]
    (sample : Finset Item) (label : Item → Label) :
    sample.card ^ 2 ≤ Fintype.card Label *
      (sample.card + ((sample ×ˢ sample).filter
        (fun p => p.1 ≠ p.2 ∧ label p.1 = label p.2)).card) := by
  classical
  let pairs := (sample ×ˢ sample).filter (fun p => label p.1 = label p.2)
  let fibre (key : Label) := sample.filter (fun i => label i = key)
  have sampleSum : (∑ k : Label, (fibre k).card) = sample.card := by
    simpa [fibre] using
      Finset.sum_card_fiberwise_eq_card_filter sample (Finset.univ : Finset Label) label
  have pairSum : (∑ k : Label, (fibre k).card ^ 2) = pairs.card := by
    have group : (∑ k : Label, (pairs.filter (fun p => label p.1 = k)).card) =
        pairs.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter pairs
        (Finset.univ : Finset Label) (fun p => label p.1)
    rw [← group]
    apply Finset.sum_congr rfl
    intro k _
    have same : pairs.filter (fun p => label p.1 = k) = fibre k ×ˢ fibre k := by
      ext p
      simp only [pairs, fibre, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨⟨ha,hb⟩,hab⟩,hk⟩ => ⟨⟨ha,hk⟩,⟨hb,hab.symm.trans hk⟩⟩,
        fun ⟨⟨ha,hka⟩,⟨hb,hkb⟩⟩ => ⟨⟨⟨ha,hb⟩,hka.trans hkb.symm⟩,hka⟩⟩
    rw [same, Finset.card_product, pow_two]
  have diag : (pairs.filter (fun p => p.1 = p.2)).card = sample.card := by
    have asImage : pairs.filter (fun p => p.1 = p.2) = sample.image (fun i => (i, i)) := by
      ext p
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · intro ⟨⟨⟨ha,_⟩,_⟩,heq⟩
        exact ⟨p.1, ha, Prod.ext rfl heq⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨⟨hi,hi⟩,rfl⟩,rfl⟩
    rw [asImage, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  have off : pairs.filter (fun p => p.1 ≠ p.2) =
      (sample ×ˢ sample).filter (fun p => p.1 ≠ p.2 ∧ label p.1 = label p.2) := by
    ext p
    simp only [pairs, Finset.mem_filter]
    tauto
  have count := Finset.card_filter_add_card_filter_not (s := pairs) (fun p => p.1 = p.2)
  rw [diag, off] at count
  have cauchy : (∑ k : Label, (fibre k).card) ^ 2 ≤
      Fintype.card Label * ∑ k : Label, (fibre k).card ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ)
      (Finset.univ : Finset Label) 1 (fun k => (fibre k).card)
  rwa [sampleSum, pairSum, ← count] at cauchy

#print axioms solution
