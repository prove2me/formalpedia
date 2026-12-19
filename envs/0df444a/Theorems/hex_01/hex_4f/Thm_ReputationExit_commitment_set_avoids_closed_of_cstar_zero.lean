-- Prove2me | Theorems.hex_01.hex_4f.Thm_ReputationExit_commitment_set_avoids_closed_of_cstar_zero
-- name    : ReputationExit.commitment_set_avoids_closed_of_cstar_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:36:25.317641+00:00
-- url     : https://prove2.me/theorems/014f5f12-41b8-5a4e-aa90-a664576c123f
-- title:
--   If $c^*(0)$ avoids a closed set $K$, so does $c^*(\varsigma)$ for small $\varsigma$
-- statement:
--   This is the continuity step in Section 5.2 of Luo, *Reputation in the Shadow of Exit* (pp. 21–22). After fixing $c^*\in c^*(0)$, the source appeals "to continuity of the problem in parameters to make the argument that the same statement holds for $c^*(\varsigma)$."
--
--   **Setting.** Consider a regime game with action bound $\bar c>0$. For each noise level $\varsigma>0$, let $c^*(\varsigma)\subseteq[0,\bar c]$ be the set of lower Stackelberg actions of the $\varsigma$-game with action set $[0,\bar c]$. Let
--
--   $$
--   c^*(0)=\limsup_{\varsigma\to0}c^*(\varsigma)
--   $$
--
--   be the set of all limits $\lim_k c_k$ with $c_k\in c^*(\varsigma_k)$ and $\varsigma_k\downarrow0$.
--
--   **Statement.** Let $K\subseteq\mathbb R$ be closed with $c^*(0)\cap K=\emptyset$. Then there is $\varsigma_0>0$ such that
--
--   $$
--   c^*(\varsigma)\cap K=\emptyset\qquad\text{for all }\varsigma\in(0,\varsigma_0).
--   $$
--
--   Every statement of the form "$c\notin K$" with $K$ closed, for example $\frac1{1+c}<\mu$ or $\mu<\frac1{1+c}$ on $[0,\bar c]$, therefore transfers from $c^*(0)$ to $c^*(\varsigma)$ for small noise. No assumption on the information structure is needed. The argument uses only compactness of $[0,\bar c]$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (definition of c*(0) and the continuity remark at the top of p. 22)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Probability.Distributions.Gaussian.Real
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory NNReal

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22 ("appeal to continuity of the problem in parameters to make the argument that the same statement holds for c*(ς)"): if no element of c*(0) = limsup c*(ς) lies in a closed set `K`, then for all small `ς > 0` no element of c*(ς) lies in `K`. -/
theorem commitment_set_avoids_closed_of_cstar_zero (G : RegimeGame) (K : Set ℝ) (hK : IsClosed K)
    (h : ∀ c ∈ G.cstarZero, c ∉ K) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo 0 ς0, ∀ c ∈ G.commitmentSet ς, c ∉ K := by sorry

end ReputationExit
