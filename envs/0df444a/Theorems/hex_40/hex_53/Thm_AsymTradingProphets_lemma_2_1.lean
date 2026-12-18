-- Prove2me | Theorems.hex_40.hex_53.Thm_AsymTradingProphets_lemma_2_1
-- name    : AsymTradingProphets.lemma_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:56.437728+00:00
-- url     : https://prove2.me/theorems/40534d3b-4d82-52cb-8a9b-878b0b4e5aa8
-- title:
--   Lemma 2.1 — LPRelax is a relaxation: LP(x*) ≥ E[OPT] for an optimal x* (Bernoulli requests, B = B0 = 1) (corrected: needs nonnegative buying prices from request 2 on)
-- statement:
--   Lemma 2.1 (arXiv:2607.01516v1, p. 8), corrected. Under the Bernoulli Assumption with $B=B_0=1$, if every buying price $b_t$ offered at a request $t\ge2$ with $p_t>0$ is nonnegative and $x^*$ is an optimal solution of LPRelax, then $\mathrm{LP}(x^*)$ is at least the expected profit $\mathbb E[\mathrm{OPT}]$ of the optimal offline algorithm. As printed, without the sign condition, the lemma is false (DISPROOF.md).
--
--   Differences from the source:
--   - correction: Lemma 2.1 for every Bernoulli instance with B = B0 = 1 (p. 8; prices unrestricted in sign, p. 3) → added hypothesis hb : 0 ≤ b_t for every request t ≥ 2 with p_t > 0; reason: the proof (pp. 24-25) sets x_{i,j} = Pr[OPT buys from i and sells to j], which assumes every purchase is resold; with a negative buying price OPT gains by buying and keeping the copy, which LPRelax cannot represent. Counterexample without it (DISPROOF.md): T = 2, p_1 = p_2 = 1, (b_1, s_1) = (1, 0), (b_2, s_2) = (-5, 0): OPT sells at request 1 and buys at request 2, E[OPT] = 5, while LP(x) = -x_{1,2} gives LP(x*) = 0. Request 1 is exempt because the offline algorithm holds its initial copy there and cannot buy; requests with p_t = 0 never offer b_t. Excluded cases: instances offering a negative buying price at some request t ≥ 2
--   - reading: Bernoulli Assumption (p. 6): request t is (b_t, s_t) w.p. p_t and (+∞, 0) otherwise; request 0 is (0, 0) with p_0 = 1 → BernoulliData: p_t ∈ [0,1] and real prices b_t, s_t on {0} ∪ [T] with p_0 = 1, b_0 = s_0 = 0; toInstance is the instance with B = B0 = 1 whose request t ∈ [T] (Lean index t - 1) has law Ber((b_t, s_t), (+∞, 0), p_t); reason: LPRelax's objective x_{i,j}(s_j - b_i) is real-valued, so the informative tuple has real prices; request 0 is the initial copy
--   - encoding: variables x_{i,j} for 0 ≤ i < j ≤ T → x : Fin (T+1) → Fin (T+1) → ℝ with x_{i,j} = 0 required for j ≤ i (part of LPFeasible); reason: Lean convention; same feasible set
--   - encoding: expected profit of the optimal offline algorithm (p. 3) → expectedOPT = ∫ OPT ∂law, OPT(x) = maximum profit over all action sequences on the realization x (pathwise, no reordering, capacity respected at every time); reason: Lean model of the prophet benchmark; maximising over all sequences with unavailable actions skipped equals maximising over feasible sequences
--   - generalization: standing convention T ≥ B0 = 1 (p. 3) → T = 0 allowed; reason: the convention is 'only for simplicity' (p. 3); with no request every quantity in the statement is 0, so the source's instances are a special case
-- source:
--   arXiv:2607.01516v1, Lemma 2.1, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_29.hex_38.Def_AsymTradingProphets_LPRelax
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma 2.1 (relaxation; arXiv:2607.01516v1, p. 8), corrected. Under the Bernoulli Assumption with
unit capacity and one initial copy, if `x*` is an optimal solution of `LPRelax` then `LP(x*)` is at
least the expected profit of the optimal offline algorithm, provided every buying price that can
be offered from request 2 on is nonnegative (`0 ≤ b_t` whenever `t ≥ 2` and `p_t > 0`; at request 1
the offline algorithm still holds its initial copy and cannot buy). Without it the lemma fails:
the offline algorithm can buy at a negative price and keep the copy, which `LPRelax` cannot
represent (DISPROOF.md). -/
theorem lemma_2_1 {T : ℕ} (d : BernoulliData T) (xstar : LPVar T) (hopt : LPOptimal d xstar)
    (hb : ∀ t : Fin (T + 1), 2 ≤ (t : ℕ) → 0 < (d.p t : ℝ) → 0 ≤ d.b t) :
    d.toInstance.expectedOPT ≤ LPObj d xstar := by sorry

end AsymTradingProphets
