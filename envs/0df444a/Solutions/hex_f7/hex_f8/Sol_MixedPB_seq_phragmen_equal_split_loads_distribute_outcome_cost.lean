-- Prove2me | solution 1 for MixedPB.seq_phragmen_equal_split_loads_distribute_outcome_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:49:56.888972+00:00
-- url     : https://prove2.me/submissions/dc7be4ec-a9e9-4796-914b-ca2463fe4343

import Theorems.hex_7c.hex_2e.Thm_MixedPB_equalSplit_payment_sum
import Theorems.hex_f3.hex_2e.Thm_MixedPB_seq_phragmen_run_properties
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P)
    (h : IsSeqPhragmenOutcome I B (equalSplitPayment I P₀) P₀ Pstar) :
    ∃ ℓf : Fin n → ℝ, SeqPhragmenRun I B (equalSplitPayment I P₀) P₀ ℓf Pstar ∧
      ∑ i, ℓf i = costSet I Pstar ∧ (∀ i, equalSplitPayment I P₀ i ≤ ℓf i) ∧
      P₀ ⊆ Pstar ∧ ExhaustiveAt I B Pstar := by
  obtain ⟨ℓf, hrun⟩ := h
  obtain ⟨hsub, -, hex, hmono, hsum⟩ :=
    seq_phragmen_run_properties I B (equalSplitPayment I P₀) ℓf P₀ Pstar hrun
  refine ⟨ℓf, hrun, ?_, hmono, hsub, hex⟩
  rw [hsum, equalSplit_payment_sum]; ring
