-- Prove2me | Theorems.hex_36.hex_db.Thm_AsymTradingProphets_theorem_1_2_v2
-- name    : AsymTradingProphets.theorem_1_2_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:02:02.168416+00:00
-- url     : https://prove2.me/theorems/36db18aa-6308-55fe-92fc-16ab9a991ddf
-- title:
--   Theorem 1.2 — non-i.i.d. unit capacity (B0 = B = 1): some online algorithm earns at least 1/22 of the optimal offline expected profit (corrected: nonnegative buying prices)
-- statement:
--   Theorem 1.2 (arXiv:2607.01516v1, p. 4). For the ATP problem with independent, not necessarily identical request distributions, $B_0=B=1$ and almost surely nonnegative buying prices ($b_t\ge0$ or $b_t=+\infty$ for every request $t$), there is an online algorithm whose expected profit is at least $1/22$ times the expected profit of the optimal offline algorithm.
--
--   Differences from the source:
--   - encoding: randomized online algorithm that knows D_1..D_T and acts on past and current tuples, its past actions and its own randomness (p. 3) → OnlineAlgorithm: a seed ω ∼ ν on an arbitrary probability space, independent of the requests, and a decision rule act ω of the list of tuples seen so far and the current inventory; an unavailable action is executed as a skip; reason: Lean model of the paper's algorithm class; past actions are functions of the seed and the past tuples, and replacing unavailable actions by skips maps the class onto itself
--   - encoding: expected profit of the optimal offline algorithm (p. 3) → expectedOPT = ∫ OPT ∂law, OPT(x) = maximum profit over all action sequences on the realization x (pathwise, no reordering, capacity respected at every time); reason: Lean model of the prophet benchmark; maximising over all sequences with unavailable actions skipped equals maximising over feasible sequences
--   - encoding: E[OPT] (implicitly finite) → hypothesis Integrable OPT; reason: the ratio statement presupposes a finite E[OPT]; without it the Bochner integral is 0 and the bound would be empty. The distributions D_t are otherwise arbitrary
--   - encoding: the algorithm achieves an expected profit → the algorithm's profit is integrable (its expectation exists) and its integral satisfies the bound; reason: the expected profit must exist; the conclusion only gets stronger
--   - generalization: standing convention T ≥ B0 = 1 (p. 3) → T = 0 allowed; reason: the convention is 'only for simplicity' (p. 3); with no request every quantity in the statement is 0, so the source's instances are a special case
--   - correction: prices of either sign (p. 3) → buying prices are almost surely nonnegative, $b_t\ge0$ (with $b_t=+\infty$ allowed); selling prices are unrestricted; reason: as printed the statement fails. With $T=2$ and i.i.d. tuples $(-2,-1)$ and $(+\infty,-1)$, each with probability $1/2$, $\mathbb E[\mathrm{OPT}]=1/2$ while every online algorithm has expected profit at most $0$, so no constant ratio holds. The source's proof goes through Lemma 2.1 and condition (8), which count the prophet's trades as buy-sell pairs and need nonnegative buying prices
--
--   **Formalization Note.** This statement supersedes `AsymTradingProphets.theorem_1_2`, which was stated for prices of either sign and was disproved. It has not been proved.
-- source:
--   arXiv:2607.01516v1, Theorem 1.2, p. 4 (PDF 4)

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model

set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Theorem 1.2 (non-I.I.D. unit capacity; arXiv:2607.01516v1, p. 4). For the ATP problem with
independent, not necessarily identical request distributions and `B0 = B = 1`, there is an online
algorithm whose expected profit is at least `1/22` times the expected profit of the optimal
offline algorithm. The distributions `D_t` are arbitrary; `E[OPT]` is assumed finite (integrable),
and the algorithm's expected profit exists (its profit is integrable).

Corrected version: buying prices are almost surely nonnegative (`hb`). For prices of either sign
the printed statement fails: with i.i.d. tuples `(-2, -1)` and `(+∞, -1)`, each with probability
`1/2`, and `T = 2`, the prophet earns `1/2` in expectation and every online algorithm at most `0`. -/
theorem theorem_1_2_v2 (I : Instance) (hB : I.B = 1) (hB0 : I.B0 = 1)
    (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    ∃ A : OnlineAlgorithm, A.IntegrableFrom I I.B0 ∧
      (1 / 22 : ℝ) * I.expectedOPT ≤ A.expectedProfit I := by sorry

end AsymTradingProphets
