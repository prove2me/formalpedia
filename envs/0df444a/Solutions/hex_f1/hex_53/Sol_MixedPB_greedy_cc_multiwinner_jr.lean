-- Prove2me | solution 1 for MixedPB.greedy_cc_multiwinner_jr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:31:15.268412+00:00
-- url     : https://prove2.me/submissions/9700098b-9f69-4209-8365-4e35d5a00f36

import Theorems.hex_48.hex_d5.Thm_MixedPB_greedy_cc_jr_up_to_any_project
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hc : ∀ p, I.cost p = 1) (Q : Finset P)
    (hQ : IsGreedyCCOutcome I I.budget ∅ Q) (N' : Finset (Fin n))
    (hN : (n : ℝ) ≤ N'.card * I.budget) (hcommon : (commonApproved I N').Nonempty) :
    ∃ i ∈ N', (I.approvals i ∩ Q).Nonempty := by
  by_contra hcon
  push Not at hcon
  have hun : ∀ i ∈ N', I.approvals i ∩ Q = ∅ := hcon
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hNne : N'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.card_empty, Nat.cast_zero, zero_mul] at hN; linarith
  obtain ⟨p, hp⟩ := hcommon
  have hpc : ∀ i ∈ N', p ∈ I.approvals i := by
    simpa [commonApproved] using hp
  by_cases hpQ : p ∈ Q
  · obtain ⟨i, hi⟩ := hNne
    have := hun i hi
    have hmem : p ∈ I.approvals i ∩ Q := Finset.mem_inter.mpr ⟨hpc i hi, hpQ⟩
    rw [this] at hmem; simp at hmem
  · have h := greedy_cc_jr_up_to_any_project I Q hQ N' hNne hun p
      (Finset.mem_sdiff.mpr ⟨hp, hpQ⟩)
    rw [hc p, div_lt_one hn] at h
    linarith
