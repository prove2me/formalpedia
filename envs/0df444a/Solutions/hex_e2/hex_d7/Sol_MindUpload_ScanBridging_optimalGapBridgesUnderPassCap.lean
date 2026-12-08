-- Prove2me | solution 1 for MindUpload.ScanBridging.optimalGapBridgesUnderPassCap
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:54:05.923955+00:00
-- url     : https://prove2.me/submissions/31157dd3-b04d-4c98-893e-e0dab227a5b6

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.Group.Nat.Defs

open scoped BigOperators

theorem solution {n : ℕ} (gapCost : Fin n → ℕ)
    (hpos : ∀ i, 0 < gapCost i) (k : ℕ) (s : Finset (Fin n)) (hs : k ≤ s.card) :
    (∀ t : Finset (Fin n), k ≤ t.card →
      (∑ i ∈ s, gapCost i) ≤ (∑ i ∈ t, gapCost i)) ↔
    s.card = k ∧ ∀ i ∈ s, ∀ j ∉ s, gapCost i ≤ gapCost j := by
  constructor
  · intro hopt
    have hcard : s.card = k := by
      by_contra hne
      have hlt : k < s.card := by omega
      have hposcard : 0 < s.card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hposcard
      have hcardt : k ≤ (s.erase i).card := by
        rw [Finset.card_erase_of_mem hi]
        omega
      have hle := hopt (s.erase i) hcardt
      have hsum := Finset.add_sum_erase s gapCost hi
      have hposi := hpos i
      omega
    refine ⟨hcard, ?_⟩
    intro i hi j hj
    have hjnot : j ∉ s.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hcardpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hcardt : k ≤ (insert j (s.erase i)).card := by
      rw [Finset.card_insert_of_notMem hjnot, Finset.card_erase_of_mem hi]
      omega
    have hle := hopt (insert j (s.erase i)) hcardt
    have hsumt : (∑ x ∈ insert j (s.erase i), gapCost x)
        = gapCost j + ∑ x ∈ s.erase i, gapCost x := Finset.sum_insert hjnot
    have hsume := Finset.add_sum_erase s gapCost hi
    omega
  · intro h t ht
    obtain ⟨hcard, hthr⟩ := h
    have hcardst : s.card ≤ t.card := by omega
    have hcardAB : (s \ t).card ≤ (t \ s).card :=
      Finset.card_sdiff_le_card_sdiff_iff.mpr hcardst
    have hsum_key : (∑ i ∈ s \ t, gapCost i) ≤ ∑ i ∈ t \ s, gapCost i := by
      by_cases hA : (s \ t).Nonempty
      · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (s \ t) gapCost hA
        have hi0s : i0 ∈ s := (Finset.mem_sdiff.mp hi0).1
        have h1 : (∑ i ∈ s \ t, gapCost i) ≤ (s \ t).card • gapCost i0 :=
          Finset.sum_le_card_nsmul _ _ _ (fun x hx => hmax x hx)
        have h2 : (t \ s).card • gapCost i0 ≤ ∑ i ∈ t \ s, gapCost i :=
          Finset.card_nsmul_le_sum _ _ _
            (fun j hj => hthr i0 hi0s j (Finset.mem_sdiff.mp hj).2)
        simp only [Nat.nsmul_eq_mul] at h1 h2
        calc (∑ i ∈ s \ t, gapCost i)
            ≤ (s \ t).card * gapCost i0 := h1
          _ ≤ (t \ s).card * gapCost i0 :=
              Nat.mul_le_mul hcardAB (le_refl _)
          _ ≤ ∑ i ∈ t \ s, gapCost i := h2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
        simp
    have hsum_s : (∑ i ∈ s, gapCost i)
        = (∑ i ∈ s \ t, gapCost i) + ∑ i ∈ s ∩ t, gapCost i := by
      conv_lhs => rw [← Finset.sdiff_union_inter s t]
      exact Finset.sum_union (Finset.disjoint_sdiff_inter s t)
    have hsum_t : (∑ i ∈ t, gapCost i)
        = (∑ i ∈ t \ s, gapCost i) + ∑ i ∈ s ∩ t, gapCost i := by
      conv_lhs => rw [← Finset.sdiff_union_inter t s]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter t s), Finset.inter_comm t s]
    omega
