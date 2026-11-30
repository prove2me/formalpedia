-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.heavy_samples
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:03:40.243134+00:00
-- url     : https://prove2.me/submissions/006d4d88-618a-40ba-9dfd-033f01418769

import Mathlib
set_option autoImplicit false
theorem solution (A H : Finset ℤ) (W : ℤ → Finset ℤ) (m θ : ℕ)
    (hW : ∀ c ∈ H, W c ⊆ A ∧ θ ≤ (W c).card) :
    ((A.powersetCard m).filter (fun R => ∃ c ∈ H, Disjoint R (W c))).card ≤
      H.card * (A.card - θ).choose m := by
  have one : ∀ c ∈ H, ((A.powersetCard m).filter (fun R => Disjoint R (W c))).card ≤
      (A.card - θ).choose m := by
    intro c hc
    have heq : ((A.powersetCard m).filter (fun R => Disjoint R (W c))) = (A \ W c).powersetCard m := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hRA, hcard⟩, hd⟩
        refine ⟨?_, hcard⟩
        intro x hx
        rw [Finset.mem_sdiff]
        exact ⟨hRA hx, Finset.disjoint_left.mp hd hx⟩
      · rintro ⟨hR, hcard⟩
        refine ⟨⟨hR.trans Finset.sdiff_subset, hcard⟩, ?_⟩
        rw [Finset.disjoint_left]
        intro x hx
        exact (Finset.mem_sdiff.mp (hR hx)).2
    rw [heq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (hW c hc).1]
    apply Nat.choose_le_choose
    have := (hW c hc).2
    omega
  have hsub : (A.powersetCard m).filter (fun R => ∃ c ∈ H, Disjoint R (W c)) ⊆
      H.biUnion (fun c => (A.powersetCard m).filter (fun R => Disjoint R (W c))) := by
    intro R hR
    rw [Finset.mem_filter] at hR
    obtain ⟨c, hc, hd⟩ := hR.2
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hR.1, hd⟩⟩
  calc ((A.powersetCard m).filter (fun R => ∃ c ∈ H, Disjoint R (W c))).card
      ≤ (H.biUnion (fun c => (A.powersetCard m).filter (fun R => Disjoint R (W c)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ H, ((A.powersetCard m).filter (fun R => Disjoint R (W c))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ H, (A.card - θ).choose m := Finset.sum_le_sum one
    _ = H.card * (A.card - θ).choose m := by rw [Finset.sum_const, smul_eq_mul]
