-- Prove2me | solution 1 for MixedPB.greedy_then_seq_phragmen_budget_pjr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:49:34.699904+00:00
-- url     : https://prove2.me/submissions/b88448bb-3ef3-4ea8-8530-3da1591f0fec

import Theorems.hex_06.hex_71.Thm_MixedPB_seq_phragmen_equal_split_mixed_pjr_plus
import Theorems.hex_dc.hex_8c.Thm_MixedPB_greedy_outcome_feasible
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (αG : ℝ) (hαG : 0 ≤ αG) (P₀ Q : Finset P)
    (hG : IsGreedyOutcome I v (αG * I.budget) ∅ P₀)
    (hQ : IsSeqPhragmenOutcome I I.budget (equalSplitPayment I P₀) P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      (1 - αG) * (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p := by
  have hB := I.budget_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hP₀ : costSet I P₀ ≤ αG * I.budget :=
    (greedy_outcome_feasible I v _ ∅ P₀ hG (by simp [costSet]; positivity)).1
  set α := (I.budget - costSet I P₀) / I.budget with hα
  have hbud : costSet I P₀ + α * I.budget = I.budget := by
    rw [hα, div_mul_cancel₀ _ hB.ne']; ring
  rw [← hbud] at hQ
  intro N' hN' p hp
  have h := seq_phragmen_equal_split_mixed_pjr_plus I α P₀ Q hQ N' hN' p hp
  have hαG' : 1 - αG ≤ α := by
    rw [hα, le_div_iff₀ hB]; linarith
  have hk : (0 : ℝ) ≤ N'.card := Nat.cast_nonneg _
  have : (1 - αG) * (N'.card : ℝ) * I.budget / (n : ℝ) ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ hn.le
    have := mul_le_mul_of_nonneg_right hαG' (mul_nonneg hk hB.le)
    nlinarith
  linarith
