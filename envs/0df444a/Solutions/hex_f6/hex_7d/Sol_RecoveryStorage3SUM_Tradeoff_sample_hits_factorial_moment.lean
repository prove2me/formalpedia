-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_hits_factorial_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:14.215801+00:00
-- url     : https://prove2.me/submissions/a5674716-ff3d-47cb-952c-d2e9182f67c3

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m k : ℕ) :
    (∑ R ∈ U.powersetCard m, (R ∩ W).card.choose k) * U.card.choose k =
      m.choose k * W.card.choose k * U.card.choose m := by
  have hsets : ∀ R : Finset α, (R ∩ W).card.choose k =
      ((W.powersetCard k).filter (fun K => K ⊆ R)).card := by
    intro R
    rw [← Finset.card_powersetCard]
    congr 1
    ext K
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]
    tauto
  have hswap : ∑ R ∈ U.powersetCard m, (R ∩ W).card.choose k =
      ∑ K ∈ W.powersetCard k, ((U.powersetCard m).filter (fun R => K ⊆ R)).card := by
    simp_rw [hsets, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  rcases lt_or_ge m k with hkm | hkm
  · -- k > m: no m-set contains a k-set
    have h0 : ∀ K ∈ W.powersetCard k, ((U.powersetCard m).filter (fun R => K ⊆ R)).card = 0 := by
      intro K hK
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro R hR hKR
      have h1 := Finset.card_le_card hKR
      rw [(Finset.mem_powersetCard.mp hK).2, (Finset.mem_powersetCard.mp hR).2] at h1
      omega
    rw [Finset.sum_eq_zero h0, Nat.choose_eq_zero_of_lt hkm]; simp
  have hK : ∀ K ∈ W.powersetCard k, ((U.powersetCard m).filter (fun R => K ⊆ R)).card =
      (U.card - k).choose (m - k) := by
    intro K hK
    obtain ⟨hKW, hKc⟩ := Finset.mem_powersetCard.mp hK
    have := Finset.card_filter_powersetCard_subset K U m (hKW.trans hW) (by omega)
    rw [hKc] at this; exact this
  rw [Finset.sum_congr rfl hK, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hcm := Nat.choose_mul (n := U.card) (k := m) (s := k) hkm
  calc W.card.choose k * (U.card - k).choose (m - k) * U.card.choose k
      = W.card.choose k * (U.card.choose k * (U.card - k).choose (m - k)) := by ring
    _ = W.card.choose k * (U.card.choose m * m.choose k) := by rw [hcm]
    _ = m.choose k * W.card.choose k * U.card.choose m := by ring
