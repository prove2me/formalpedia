-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:39:36.583136+00:00
-- url     : https://prove2.me/submissions/698b4d09-20e3-4e88-91ef-6b3ac9b9e42f

import Mathlib.GroupTheory.Index
import Mathlib.Data.Finset.Card

theorem solution :
    (∀ {α : Type} [DecidableEq α] (S A B : Finset α),
      2 * A.card ≤ S.card → 2 * B.card ≤ S.card → A ∪ B = S →
      2 * A.card = S.card ∧ 2 * B.card = S.card ∧ Disjoint A B) ∧
    (∀ {G : Type} [AddCommGroup G] [Finite G] (H K : AddSubgroup G), H < K →
      2 * Nat.card H ≤ Nat.card K) := by
  refine ⟨?_, ?_⟩
  · intro α _ S A B hA hB hcov
    have h1 := Finset.card_union_add_card_inter A B
    rw [hcov] at h1
    have h0 : (A ∩ B).card = 0 := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [Finset.card_eq_zero] at h0
    exact Finset.disjoint_iff_inter_eq_empty.mpr h0
  · intro G _ _ H K hHK
    have hmul := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup G) H K bot_le hHK.le
    rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at hmul
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hne1 : H.relIndex K ≠ 1 := by
      rw [Ne, AddSubgroup.relIndex_eq_one]
      exact fun h => (lt_irrefl _ (lt_of_lt_of_le hHK h))
    have hne0 : H.relIndex K ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; omega
    have h2 : 2 ≤ H.relIndex K := by omega
    calc 2 * Nat.card H ≤ H.relIndex K * Nat.card H := Nat.mul_le_mul_right _ h2
      _ = Nat.card K := by rw [mul_comm]; exact hmul
