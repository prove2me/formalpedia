-- Prove2me | Theorems.hex_1d.hex_de.Thm_Prove2MePlacticCentralizerMode_every_mode_limit
-- name    : Prove2MePlacticCentralizerMode.every_mode_limit
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:20:15.453207+00:00
-- url     : https://prove2.me/theorems/1dde1955-596c-58ed-95df-051577729d60
-- title:
--   All maximizing indices have the same asymptotic proportion
-- statement:
--   For each n≥2 use the binomial-basis coefficients of the count of length-n words centralizing the letter 1. For every sequence selecting a maximal coefficient at each n, its index divided by n tends to 1/(2 log 2). The same limit holds for modal packed-word counts. [Original source](https://arxiv.org/abs/2410.20460) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sagan-wilson-plactic-mode/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sagan-wilson-plactic-mode/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/sagan-wilson-plactic-mode/FORMALIZATION.md)
-- source:
--   Sagan and Wilson, Centralizers in the plactic monoid, Conjecture 7.3(d), https://arxiv.org/abs/2410.20460

import Definitions.hex_7f.hex_9e.Def_Prove2MePlacticCentralizerMode

open Prove2MePlacticCentralizerMode

open scoped BigOperators

theorem Prove2MePlacticCentralizerMode.every_mode_limit :
    ∀ u v : ℕ → ℕ,
      (∀ n : ℕ, 2 ≤ n → u n < n ∧ ∀ k < n, row n k ≤ row n (u n)) →
      (∀ n : ℕ, 2 ≤ n → v n ≤ n ∧ ∀ k ≤ n, packedCount n k ≤ packedCount n (v n)) →
      Filter.Tendsto (fun n : ℕ => (u n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) ∧
      Filter.Tendsto (fun n : ℕ => (v n : ℝ)/n) Filter.atTop (nhds (1/(2*Real.log 2))) := by sorry
