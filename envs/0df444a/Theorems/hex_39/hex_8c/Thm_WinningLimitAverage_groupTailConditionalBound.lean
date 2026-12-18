-- Prove2me | Theorems.hex_39.hex_8c.Thm_WinningLimitAverage_groupTailConditionalBound
-- name    : WinningLimitAverage.groupTailConditionalBound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:35.826674+00:00
-- url     : https://prove2.me/theorems/398c18e5-8f27-52ae-8c2d-7e10213a5e14
-- title:
--   Lemma 3.4 — $\Pr[\mathcal A_{i,t}\mid\mathcal A_{i,t-1}]\le\Pr[\mathcal A_{i,1}]$
-- statement:
--   In the setting of the proof of Theorem 3.1, Case 1 (voter groups $V_1,\dots,V_k$, $c_i=\arg\max_a\sum_{v\in V_i}s_{v,a}$, $S=\{c_1,\dots,c_k\}$, outsider $a_0$ with the score vector of a fresh candidate, $\mathcal A_{i,q}=\{|a_0\succ_{\mathcal P_i}S|\ge q\}$), for every $i\in[k]$, every $q\in\{0,\dots,\lceil n/k\rceil\}$ and every $t\in\{1,\dots,q\}$,
--   $$\Pr[\mathcal A_{i,t}\mid\mathcal A_{i,t-1}]\le\Pr[\mathcal A_{i,1}].$$
--   Here $n\ge1$ voters and $m\ge1$ candidates.
--
--   Differences from the source:
--   - reading: a_0 "an arbitrary fixed candidate in [m] ∖ S", whose score vector is then "relaxed to that of a fresh candidate" → a_0 is a fresh candidate: an independent Unif[0,1]^n score vector, outside the argmax; reason: printed p. 14 announces the relaxation for the subsequent proof, which contains Lemma 3.4; its (independence) step on printed p. 16 uses it
--   - reading: Pr_{𝒫∼IC(n,m)}, with c_i defined from scores and the subscript s_{a,v} → probability under the score model (scores of the m candidates and of a_0), c_i = argmax_a ∑_{v∈V_i} s v a; reason: the construction of c_i is in the score model (printed p. 13); s_{a,v} is the paper's transposed subscript for s_{v,a}
--   - encoding: argmax c_i; q ∈ {0, …, ⌈n/k⌉} from the surrounding sum; m ≥ 1 → least-index maximiser; hypotheses q ≤ ⌈n/k⌉, 1 ≤ t ≤ q; [NeZero m]; conditional probability μ[|A](B); reason: ties of the argmax have probability 0; q is the range of the sum on printed p. 15; an argmax needs a candidate
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, Lemma 3.4, printed p. 15, PDF 16 (setting printed pp. 13–15)

import Mathlib
import Definitions.hex_af.hex_ba.Def_WinningLimitAverage_GroupBestCommittee

namespace WinningLimitAverage

open MeasureTheory ProbabilityTheory

/-- **Lemma 3.4** (arXiv:2602.04815v1, printed p. 15, PDF 16; setting of printed pp. 13–15). In
the proof of Theorem 3.1, Case 1: the voters are split into the groups `V_1, …, V_k`,
`c_i = argmax_a ∑_{v ∈ V_i} s_{v,a}`, `S = {c_1, …, c_k}`, the outsider `a_0` has the score
vector of a fresh candidate, and `𝒜_{i,q} = {|a_0 ≻_{𝒫_i} S| ≥ q}`. Then for every
`q ∈ {0, …, ⌈n/k⌉}` and every `t ∈ {1, …, q}`,
`Pr[𝒜_{i,t} | 𝒜_{i,t−1}] ≤ Pr[𝒜_{i,1}]`.

**Formalization Note** The sample space is the score matrix of the `m` candidates together with
the fresh score vector of `a_0` (`freshMeasure`, all scores independent `Unif[0,1]`); the group
`i : Fin k` is the paper's `V_{i+1}`; there is at least one candidate (`[NeZero m]`) so that the
maximisers `c_i` exist. `μ[|A] B` is the conditional probability `Pr[B | A]`. -/
theorem groupTailConditionalBound (n m k : ℕ) [NeZero m] (hn : 0 < n) (i : Fin k) (q t : ℕ)
    (hq : q ≤ ⌈(n : ℝ) / k⌉₊) (ht1 : 1 ≤ t) (htq : t ≤ q) :
    (freshMeasure n m)[|eventA k i (t - 1)] (eventA k i t) ≤
      freshMeasure n m (eventA k i 1) := by sorry

end WinningLimitAverage
