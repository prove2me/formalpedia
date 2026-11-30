-- Prove2me | solution 1 for ThreeSumFuture.adaptive_cache_batch_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:16:02.408781+00:00
-- url     : https://prove2.me/submissions/3bea413a-3e9b-4467-8ec8-bd40641f4483

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

open scoped BigOperators

theorem solution {Q P : Type} [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq P]
    (neighbors : P → Finset Q) (m t D : ℕ) 
    (hdeg : ∀ p, (neighbors p).card ≤ D)
    (hchoose : Fintype.card P * (D.choose t * (Fintype.card Q - t).choose (m - t)) <
      (Fintype.card Q).choose m) :
    ∃ batch : Finset Q, batch.card = m ∧
      (∀ p, ((neighbors p) ∩ batch).card < t) ∧
      ∀ store : Finset P,
        (∑ p : P, ((neighbors p) ∩ batch).card) ≤
          (∑ p ∈ Finset.univ \ store, ((neighbors p) ∩ batch).card) + store.card * t := by
  classical
  let U := (Finset.univ : Finset Q)
  let completions (small : Finset Q) :=
    ((U \ small).powersetCard (m - t)).image (fun rest => small ∪ rest)
  let badFor (p : P) := ((neighbors p).powersetCard t).biUnion completions
  let bad := (Finset.univ : Finset P).biUnion badFor
  have hext (small : Finset Q) (hs : small.card = t) :
      (completions small).card ≤ (Fintype.card Q - t).choose (m - t) := by
    calc
      _ ≤ ((U \ small).powersetCard (m - t)).card := Finset.card_image_le
      _ = _ := by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ small),
          Finset.card_univ, hs]
  have hbadFor (p : P) :
      (badFor p).card ≤ D.choose t * (Fintype.card Q - t).choose (m - t) := by
    calc
      _ ≤ ∑ small ∈ (neighbors p).powersetCard t, (completions small).card := Finset.card_biUnion_le
      _ ≤ ∑ _small ∈ (neighbors p).powersetCard t, (Fintype.card Q - t).choose (m - t) := by
        exact Finset.sum_le_sum fun small hs => hext small (Finset.mem_powersetCard.mp hs).2
      _ = (neighbors p).card.choose t * (Fintype.card Q - t).choose (m - t) := by
        simp [Finset.card_powersetCard]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.choose_le_choose t (hdeg p))
  have hbad : bad.card ≤ Fintype.card P * (D.choose t * (Fintype.card Q - t).choose (m - t)) := by
    calc
      _ ≤ ∑ p : P, (badFor p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : P, D.choose t * (Fintype.card Q - t).choose (m - t) := by
        exact Finset.sum_le_sum fun p _ => hbadFor p
      _ = _ := by simp
  have hbatch : ∃ batch ∈ U.powersetCard m, batch ∉ bad := by
    by_contra! h
    have hcard := Finset.card_le_card (show U.powersetCard m ⊆ bad from h)
    rw [Finset.card_powersetCard, show U.card = Fintype.card Q by simp [U]] at hcard
    exact (not_lt_of_ge (hcard.trans hbad)) hchoose
  obtain ⟨batch, hb, hout⟩ := hbatch
  have hbsize := (Finset.mem_powersetCard.mp hb).2
  have hsmall (p : P) : ((neighbors p) ∩ batch).card < t := by
    by_contra! h
    obtain ⟨w, hw, hwt⟩ := Finset.exists_subset_card_eq h
    have hwn : w ⊆ neighbors p := fun x hx => (Finset.mem_inter.mp (hw hx)).1
    have hwb : w ⊆ batch := fun x hx => (Finset.mem_inter.mp (hw hx)).2
    have hrest : batch \ w ∈ (U \ w).powersetCard (m - t) := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, by rw [Finset.card_sdiff_of_subset hwb, hbsize, hwt]⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    apply hout
    apply Finset.mem_biUnion.mpr
    refine ⟨p, Finset.mem_univ p, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨w, Finset.mem_powersetCard.mpr ⟨hwn, hwt⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨batch \ w, hrest, Finset.union_sdiff_of_subset hwb⟩
  refine ⟨batch, hbsize, hsmall, ?_⟩
  intro store
  have hstore : (∑ p ∈ store, ((neighbors p) ∩ batch).card) ≤ store.card * t := by
    calc
      _ ≤ ∑ _p ∈ store, t := Finset.sum_le_sum (fun p _ => (hsmall p).le)
      _ = _ := by simp
  rw [← Finset.sum_sdiff (Finset.subset_univ store)]
  exact Nat.add_le_add_left hstore _


