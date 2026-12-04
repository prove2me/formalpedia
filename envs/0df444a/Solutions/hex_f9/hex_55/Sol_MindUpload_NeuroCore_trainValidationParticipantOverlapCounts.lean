-- Prove2me | solution 1 for MindUpload.NeuroCore.trainValidationParticipantOverlapCounts
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:46:21.766286+00:00
-- url     : https://prove2.me/submissions/c93a5536-2e98-41c3-865f-47f5cae0f0b8

import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

theorem solution
    {W : Type*} [DecidableEq W] (S P : Finset W) (hP : P ⊆ S) (t v : ℕ) :
    let splits := (S.powersetCard t).sigma (fun A => (S \ A).powersetCard v)
    let noTrain := splits.filter (fun z => Disjoint z.1 P)
    let unseen := noTrain.filter (fun z => Disjoint z.2 P)
    (splits \ noTrain).card =
      (S.card.choose t - (S.card - P.card).choose t) * (S.card - t).choose v ∧
    (noTrain \ unseen).card =
      (S.card - P.card).choose t * (S.card - t).choose v -
      (S.card - P.card).choose t * (S.card - P.card - t).choose v ∧
    unseen.card = (S.card - P.card).choose t * (S.card - P.card - t).choose v := by
  intro splits noTrain unseen
  have hSP : (S \ P).card = S.card - P.card := Finset.card_sdiff_of_subset hP
  have hNT : noTrain = ((S \ P).powersetCard t).sigma (fun A => (S \ A).powersetCard v) := by
    ext ⟨A, B⟩
    simp only [noTrain, splits, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hA, hAc⟩, hB⟩, hd⟩
      exact ⟨⟨Finset.subset_sdiff.2 ⟨hA, hd⟩, hAc⟩, hB⟩
    · rintro ⟨⟨hA, hAc⟩, hB⟩
      have := Finset.subset_sdiff.1 hA
      exact ⟨⟨⟨this.1, hAc⟩, hB⟩, this.2⟩
  have hUN : unseen = ((S \ P).powersetCard t).sigma (fun A => ((S \ P) \ A).powersetCard v) := by
    ext ⟨A, B⟩
    simp only [unseen, hNT, Finset.mem_filter, Finset.mem_sigma, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hA, hB, hBc⟩, hd⟩
      refine ⟨hA, ?_, hBc⟩
      intro x hx
      have := Finset.mem_sdiff.1 (hB hx)
      exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨this.1, Finset.disjoint_left.1 hd hx⟩, this.2⟩
    · rintro ⟨hA, hB, hBc⟩
      refine ⟨⟨hA, fun x hx => ?_, hBc⟩, ?_⟩
      · have := Finset.mem_sdiff.1 (hB hx)
        exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 this.1).1, this.2⟩
      · exact Finset.disjoint_left.2 fun x hx hxP =>
          (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 (hB hx)).1).2 hxP
  have cSplits : splits.card = S.card.choose t * (S.card - t).choose v := by
    simp only [splits, Finset.card_sigma]
    rw [Finset.sum_const_nat (m := (S.card - t).choose v), Finset.card_powersetCard]
    intro A hA
    obtain ⟨hA, hAc⟩ := Finset.mem_powersetCard.1 hA
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hA, hAc]
  have cNT : noTrain.card = (S.card - P.card).choose t * (S.card - t).choose v := by
    rw [hNT, Finset.card_sigma, Finset.sum_const_nat (m := (S.card - t).choose v),
      Finset.card_powersetCard, hSP]
    intro A hA
    obtain ⟨hA, hAc⟩ := Finset.mem_powersetCard.1 hA
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (hA.trans Finset.sdiff_subset), hAc]
  have cUN : unseen.card = (S.card - P.card).choose t * (S.card - P.card - t).choose v := by
    rw [hUN, Finset.card_sigma, Finset.sum_const_nat (m := (S.card - P.card - t).choose v),
      Finset.card_powersetCard, hSP]
    intro A hA
    obtain ⟨hA, hAc⟩ := Finset.mem_powersetCard.1 hA
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hA, hAc, hSP]
  refine ⟨?_, ?_, cUN⟩
  · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), cSplits, cNT, Nat.sub_mul]
  · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), cNT, cUN]
