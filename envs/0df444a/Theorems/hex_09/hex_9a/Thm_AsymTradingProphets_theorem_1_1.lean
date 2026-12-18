-- Prove2me | Theorems.hex_09.hex_9a.Thm_AsymTradingProphets_theorem_1_1
-- name    : AsymTradingProphets.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:51:07.883483+00:00
-- url     : https://prove2.me/theorems/099a36ba-01d5-5dd1-9010-01e8ff6730f8
-- title:
--   Theorem 1.1 — no initial inventory: for every B there is an instance with B0 = 0, E[OPT] > 0 and every online algorithm earning at most 0
-- statement:
--   Theorem 1.1 (arXiv:2607.01516v1, p. 3). For every capacity $B\ge1$ there is an ATP instance with $B_0=0$ (and $B_0\le T$, $B\le B_0+T$) whose optimal offline algorithm has expected profit strictly greater than $0$, while no online algorithm has expected profit greater than $0$.
--
--   Differences from the source:
--   - encoding: randomized online algorithm that knows D_1..D_T and acts on past and current tuples, its past actions and its own randomness (p. 3) → OnlineAlgorithm: a seed ω ∼ ν on an arbitrary probability space, independent of the requests, and a decision rule act ω of the list of tuples seen so far and the current inventory; an unavailable action is executed as a skip; reason: Lean model of the paper's algorithm class; past actions are functions of the seed and the past tuples, and replacing unavailable actions by skips maps the class onto itself
--   - encoding: expected profit of the optimal offline algorithm (p. 3) → expectedOPT = ∫ OPT ∂law, OPT(x) = maximum profit over all action sequences on the realization x (pathwise, no reordering, capacity respected at every time); reason: Lean model of the prophet benchmark; maximising over all sequences with unavailable actions skipped equals maximising over feasible sequences
--   - encoding: E[OPT] > 0 → Integrable OPT ∧ 0 < ∫ OPT; reason: the expectation is finite and positive; the conclusion only gets stronger
--   - encoding: 'no online algorithm can achieve an expected profit better than 0' → ∀ A, expectedProfit A ≤ 0, with the Bochner integral (an algorithm whose profit has no expectation gets the value 0); reason: for algorithms whose expected profit exists this is the source claim; others have no expected profit to compare
-- source:
--   arXiv:2607.01516v1, Theorem 1.1, p. 3 (PDF 3)

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Theorem 1.1 (no initial inventory; arXiv:2607.01516v1, p. 3). For every capacity `B ≥ 1`
there is an ATP instance with capacity `B` and `B0 = 0` (within the model's standing conventions
`B0 ≤ T`, `B ≤ B0 + T`) whose optimal offline algorithm has finite, strictly positive expected
profit, while every online algorithm has expected profit at most `0`. -/
theorem theorem_1_1 (B : ℕ) (hB : 1 ≤ B) :
    ∃ I : Instance, I.B = B ∧ I.B0 = 0 ∧ I.B0 ≤ I.T ∧ I.B ≤ I.B0 + I.T ∧
      Integrable I.OPT I.law ∧ 0 < I.expectedOPT ∧
      ∀ A : OnlineAlgorithm, A.expectedProfit I ≤ 0 := by sorry

end AsymTradingProphets
