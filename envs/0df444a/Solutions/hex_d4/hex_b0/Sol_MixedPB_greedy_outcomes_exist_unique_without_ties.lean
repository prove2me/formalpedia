-- Prove2me | solution 1 for MixedPB.greedy_outcomes_exist_unique_without_ties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:45:00.788691+00:00
-- url     : https://prove2.me/submissions/91083c7d-a64a-4093-8ead-95ae91ac8569

import Theorems.hex_d7.hex_f3.Thm_MixedPB_exists_greedy_outcome
import Theorems.hex_83.hex_4a.Thm_MixedPB_exists_greedy_early_stopping_outcome
import Theorems.hex_73.hex_2c.Thm_MixedPB_exists_value_greedy_outcome
import Theorems.hex_2c.hex_0f.Thm_MixedPB_greedy_outcomes_unique_without_ties

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P) :
    ((Function.Injective fun p => (supporters I p).card) →
      ∀ (v : GreedyVariant) (B : ℝ) (P₀ : Finset P), ∃! T, IsGreedyOutcome I v B P₀ T) ∧
    ∀ μ : P → ℝ, Function.Injective (projectValue I μ) →
      ∀ (B : ℝ) (P₀ : Finset P), ∃! T, IsValueGreedyOutcome I μ B P₀ T := by
  have hU := greedy_outcomes_unique_without_ties I
  refine ⟨fun hinj v B P₀ => ?_, fun μ hinj B P₀ => ?_⟩
  · have hex : ∃ T, IsGreedyOutcome I v B P₀ T := by
      cases v with
      | standard => exact exists_greedy_outcome I B P₀
      | earlyStopping => exact exists_greedy_early_stopping_outcome I B P₀
    obtain ⟨T, hT⟩ := hex
    exact ⟨T, hT, fun T' hT' => (hU.1 hinj v B P₀ T T' hT hT').symm⟩
  · obtain ⟨T, hT⟩ := exists_value_greedy_outcome I μ B P₀
    exact ⟨T, hT, fun T' hT' => (hU.2 μ hinj B P₀ T T' hT hT').symm⟩
