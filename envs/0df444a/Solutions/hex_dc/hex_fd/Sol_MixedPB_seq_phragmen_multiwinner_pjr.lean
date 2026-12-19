-- Prove2me | solution 1 for MixedPB.seq_phragmen_multiwinner_pjr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:33:35.153944+00:00
-- url     : https://prove2.me/submissions/b569f66d-4d17-4e3c-aacd-5d223de09b2f

import Theorems.hex_a6.hex_ef.Thm_MixedPB_seq_phragmen_pjr_plus_up_to_any_project
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hc : ∀ p, I.cost p = 1) (Q : Finset P)
    (hQ : IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q)
    (N' : Finset (Fin n)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hN : (ℓ : ℝ) * n ≤ N'.card * I.budget) (hcommon : ℓ ≤ (commonApproved I N').card) :
    ℓ ≤ (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i).card := by
  by_contra hlt
  push Not at hlt
  set F := Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i with hF
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hNne : N'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.card_empty, Nat.cast_zero, zero_mul] at hN
    have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    nlinarith
  obtain ⟨i0, hi0⟩ := hNne
  have hsub : commonApproved I N' ∩ Q ⊆ F := by
    intro q hq
    rw [Finset.mem_inter] at hq
    rw [hF, Finset.mem_filter]
    refine ⟨hq.2, i0, hi0, ?_⟩
    have := hq.1
    simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this i0 hi0
  have hcard := Finset.card_le_card hsub
  have hdiff : (commonApproved I N' \ Q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h2 : commonApproved I N' ⊆ commonApproved I N' ∩ Q := by
      intro q hq
      rw [Finset.mem_inter]
      refine ⟨hq, ?_⟩
      by_contra hqQ
      have : q ∈ commonApproved I N' \ Q := Finset.mem_sdiff.mpr ⟨hq, hqQ⟩
      rw [h] at this; simp at this
    have := Finset.card_le_card h2
    omega
  obtain ⟨p, hp⟩ := hdiff
  have h := seq_phragmen_pjr_plus_up_to_any_project I Q hQ N' ⟨i0, hi0⟩ p hp
  have hcost : costSet I F = F.card := by
    unfold costSet; simp [hc]
  rw [← hF, hcost, hc p, div_lt_iff₀ hn] at h
  have hFl : (F.card : ℝ) + 1 ≤ ℓ := by exact_mod_cast hlt
  nlinarith
