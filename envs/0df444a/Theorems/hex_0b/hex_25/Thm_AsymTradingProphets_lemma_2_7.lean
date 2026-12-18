-- Prove2me | Theorems.hex_0b.hex_25.Thm_AsymTradingProphets_lemma_2_7
-- name    : AsymTradingProphets.lemma_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:48.71672+00:00
-- url     : https://prove2.me/theorems/0b258cc4-ecc4-51df-a837-d6a0a2c3efb5
-- title:
--   Lemma 2.7 — Algorithm 2's intervals on Algorithm 1's output carry ≤ 2.5 buys and sells each, and trades with i ≠ 0 span at most two adjacent intervals
-- statement:
--   Lemma 2.7 (arXiv:2607.01516v1, p. 10). Let $\tilde x$ be the output of Algorithm 1 on an optimal solution of LPRelax and $[\ell_1,r_1],\dots,[\ell_D,r_D]$ (in order) the output of Algorithm 2 on $\tilde x$. Then (i) $\sum_{i=\ell_d}^{r_d}q^b_i(\tilde x)\le2.5$ and $\sum_{i=\ell_d}^{r_d}q^s_i(\tilde x)\le2.5$ for every $d$; (ii) if $\tilde x_{i,j}>0$, $i\ne0$, $i\in[\ell_d,r_d]$ and $j\in[\ell_{d'},r_{d'}]$, then $d'\le d+1$.
--
--   Differences from the source:
--   - reading: Bernoulli Assumption (p. 6): request t is (b_t, s_t) w.p. p_t and (+∞, 0) otherwise; request 0 is (0, 0) with p_0 = 1 → BernoulliData: p_t ∈ [0,1] and real prices b_t, s_t on {0} ∪ [T] with p_0 = 1, b_0 = s_0 = 0; toInstance is the instance with B = B0 = 1 whose request t ∈ [T] (Lean index t - 1) has law Ber((b_t, s_t), (+∞, 0), p_t); reason: LPRelax's objective x_{i,j}(s_j - b_i) is real-valued, so the informative tuple has real prices; request 0 is the initial copy
--   - encoding: variables x_{i,j} for 0 ≤ i < j ≤ T → x : Fin (T+1) → Fin (T+1) → ℝ with x_{i,j} = 0 required for j ≤ i (part of LPFeasible); reason: Lean convention; same feasible set
--   - reading: 'the output x̃ of Algorithm 1' (termination is not proved in the paper) → IsAlg1Output x* x̃: x̃ is reached from x* by finitely many iterations of lines 3-5 and no crossing pair 0 ≤ i < i' < j' < j with x̃_{i,j}, x̃_{i',j'} > 0 is left; reason: an output of the while loop is exactly a terminal point of a finite run
--   - encoding: intervals indexed d ∈ [D] → intervals indexed from 0 (positions in the list alg2 x̃); reason: shifting both d and d' by one leaves d' ≤ d + 1 unchanged
--   - generalization: standing convention T ≥ B0 = 1 (p. 3) → T = 0 allowed; reason: the convention is 'only for simplicity' (p. 3); with no request every quantity in the statement is 0, so the source's instances are a special case
-- source:
--   arXiv:2607.01516v1, Lemma 2.7, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_64.hex_1c.Def_AsymTradingProphets_Uncrossing
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma 2.7 (arXiv:2607.01516v1, pp. 10-11). Let `x̃` be the output of Algorithm 1 on an optimal
solution `x*` of `LPRelax`, and let `[l_1, r_1], …, [l_D, r_D]` (in order) be the output of
Algorithm 2 on `x̃`. Then (i) for every `d`, `Σ_{i=l_d}^{r_d} q^b_i(x̃) ≤ 2.5` and
`Σ_{i=l_d}^{r_d} q^s_i(x̃) ≤ 2.5`; (ii) for every `(i, j)` with `x̃_{i,j} > 0` and `i ≠ 0`, if
`i ∈ [l_d, r_d]` and `j ∈ [l_{d'}, r_{d'}]` then `d' ≤ d + 1`. -/
theorem lemma_2_7 {T : ℕ} (d : BernoulliData T) (xstar xt : LPVar T) (hopt : LPOptimal d xstar)
    (hout : IsAlg1Output xstar xt) :
    (∀ I ∈ alg2 xt, qbSum xt I.1 I.2 ≤ 5 / 2 ∧ qsSum xt I.1 I.2 ≤ 5 / 2) ∧
    (∀ i j : Fin (T + 1), 0 < xt i j → i ≠ 0 →
      ∀ a c : Fin (alg2 xt).length,
        ((alg2 xt)[a].1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (alg2 xt)[a].2) →
        ((alg2 xt)[c].1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ (alg2 xt)[c].2) →
        (c : ℕ) ≤ (a : ℕ) + 1) := by sorry

end AsymTradingProphets
