-- Prove2me | Theorems.hex_13.hex_9b.Thm_AsymTradingProphets_lemma_3_5
-- name    : AsymTradingProphets.lemma_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:55:05.660784+00:00
-- url     : https://prove2.me/theorems/139b17c0-cc6d-5663-ba08-df4daade4306
-- title:
--   Lemma 3.5 — with B = B0 = 1 and (8), Algorithm 4 on (y″, z″) gets expected profit exactly LP(y″, z″)/2
-- statement:
--   Lemma 3.5 (arXiv:2607.01516v1, p. 19). With $B=B_0=1$ and an optimal solution $(y^*,z^*)$ of LPIID satisfying (8), Algorithm 4 run on $(y'',z'')$ (dropping the initial copy with probability $1/2$) has expected profit exactly $\tfrac12\mathrm{LP}(y'',z'')$.
--
--   Differences from the source:
--   - encoding: D has support size K: type k is (b(k), s(k)) with probability p(k) (p. 15) → FiniteTypeDist K: a PMF w on Fin K with w k ≠ 0 and pairwise distinct tuples (b(k), s(k)), b(k) ∈ ℝ ∪ {+∞}; reason: support of size K means K distinct tuples of positive probability; Algorithms 3 and 4 read the type off the tuple
--   - encoding: LPIID objective T Σ_k (s(k) y_k - b(k) z_k) with b(k) possibly +∞ → IIDFeasible adds z_k = 0 when b(k) = +∞, and the objective uses b(k) only where it is finite; reason: a buy at price +∞ is impossible (objective -∞); optimal solutions and every statement about them are unchanged
--   - encoding: Algorithm 4 line 2: drop the initial copy with probability 0.5; ρ_t ∼ U[0,1] → half start (inventory 1 or 0 w.p. 1/2 each, independent of everything else); the seed is (ρ_t)_{t ∈ [T]} with the uniform (Lebesgue) law on [0,1]^T; reason: a dropped copy is never sold and blocks nothing, i.e. the run starts with inventory 0; the event that ρ_t lies in both action intervals has probability 0
--   - encoding: the algorithm achieves an expected profit → the algorithm's profit is integrable (its expectation exists) and its integral satisfies the bound; reason: the expected profit must exist; the conclusion only gets stronger
-- source:
--   arXiv:2607.01516v1, Lemma 3.5, p. 19 (PDF 19)

import Mathlib
import Definitions.hex_8c.hex_c3.Def_AsymTradingProphets_IID
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma 3.5 (arXiv:2607.01516v1, p. 19). With `B = B0 = 1` and an optimal solution `(y*, z*)` of
`LPIID` satisfying (8), Algorithm 4 run on `(y'', z'')` (dropping the initial copy with probability
`1/2`) gets an expected profit of exactly `LP(y'', z'') / 2`. -/
theorem lemma_3_5 {K : ℕ} (d : FiniteTypeDist K) (T : ℕ) (y z : Fin K → ℝ)
    (hopt : d.IIDOptimal T 1 1 y z) (h8 : Cond8 T 1 y z) :
    (alg4 d T (ySplit2 T y) (zSplit2 z)).IntegrableFrom (d.iidInstance T 1 1 le_rfl le_rfl) 1 ∧
    (alg4 d T (ySplit2 T y) (zSplit2 z)).IntegrableFrom (d.iidInstance T 1 1 le_rfl le_rfl) 0 ∧
    (alg4 d T (ySplit2 T y) (zSplit2 z)).halfStartProfit (d.iidInstance T 1 1 le_rfl le_rfl) =
      (1 / 2 : ℝ) * d.IIDLP T (ySplit2 T y) (zSplit2 z) := by sorry

end AsymTradingProphets
