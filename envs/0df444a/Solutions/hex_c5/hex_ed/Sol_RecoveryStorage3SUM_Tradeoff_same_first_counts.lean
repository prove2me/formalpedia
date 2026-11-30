-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.same_first_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:44:21.791724+00:00
-- url     : https://prove2.me/submissions/6ffa8aa7-5264-426e-84e6-02c01c4e0c41

import Mathlib

set_option autoImplicit false

theorem solution (A B : Finset ℤ) :
    (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter
        (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2)).card = A.card * B.card ∧
      (((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun x => x.1.1 = x.2.1)).card = A.card * B.card ^ 2 := by
  constructor
  · have : ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter
        (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2) =
        (A ×ˢ B).image (fun y => (y, y)) := by
      ext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq,
        Prod.exists]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, _, _⟩, h1, h2⟩
        exact ⟨a, b, ⟨ha, hb⟩, ⟨rfl, rfl⟩, h1, by subst h1; linarith⟩
      · rintro ⟨x, y, ⟨hx, hy⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨⟨⟨hx, hy⟩, hx, hy⟩, rfl, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun y z h => (Prod.mk.inj h).1),
      Finset.card_product]
  · have : ((A ×ˢ B) ×ˢ (A ×ˢ B)).filter (fun x => x.1.1 = x.2.1) =
        (A ×ˢ (B ×ˢ B)).image (fun y => ((y.1, y.2.1), (y.1, y.2.2))) := by
      ext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq,
        Prod.exists]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, _, hb'⟩, h1⟩
        exact ⟨a, b, b', ⟨ha, hb, hb'⟩, ⟨rfl, rfl⟩, h1, rfl⟩
      · rintro ⟨x, y, z, ⟨hx, hy, hz⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨⟨⟨hx, hy⟩, hx, hz⟩, rfl⟩
    rw [this, Finset.card_image_of_injective, Finset.card_product, Finset.card_product, sq]
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ := h
    rfl
