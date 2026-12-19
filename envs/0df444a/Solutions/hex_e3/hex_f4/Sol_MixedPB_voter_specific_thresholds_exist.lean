-- Prove2me | solution 1 for MixedPB.voter_specific_thresholds_exist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:35:05.472677+00:00
-- url     : https://prove2.me/submissions/96708627-a2f9-4912-a861-7adf61d17e61

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ) (pre : Finset P) :
    ∃ w : Fin n → ℝ, ∀ i,
      ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I μ B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I μ B_MES pre p ∧ projectValue I μ p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I μ B_MES pre q → projectValue I μ q ≤ w i) := by
  classical
  set E : Fin n → Finset ℝ := fun i =>
    ((I.approvals i).filter fun p => ThresholdEligible I μ B_MES pre p).image
      (projectValue I μ) with hE
  refine ⟨fun i => if h : (E i).Nonempty then (E i).max' h else 0, fun i => ?_⟩
  by_cases h : (E i).Nonempty
  · right
    simp only [dif_pos h]
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.1 ((E i).max'_mem h)
    rw [Finset.mem_filter] at hp
    refine ⟨⟨p, hp.1, hp.2, hpv⟩, fun q hq hel => ?_⟩
    exact (E i).le_max' _ (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hel⟩, rfl⟩)
  · left
    refine ⟨fun ⟨p, hp, hel⟩ => h ⟨_, Finset.mem_image.2
      ⟨p, Finset.mem_filter.2 ⟨hp, hel⟩, rfl⟩⟩, ?_⟩
    simp only [dif_neg h]
