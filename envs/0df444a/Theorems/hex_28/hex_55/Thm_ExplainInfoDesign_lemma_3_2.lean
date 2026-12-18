-- Prove2me | Theorems.hex_28.hex_55.Thm_ExplainInfoDesign_lemma_3_2
-- name    : ExplainInfoDesign.lemma_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:32:29.474873+00:00
-- url     : https://prove2.me/theorems/28556805-468c-5113-8afc-de6a48b7ecea
-- title:
--   Lemma 3.2 — the better of the greedy policies π1 (4) and π2 (5) keeps 2/3 of a two-signal policy on [0,1]
-- statement:
--   **Lemma 3.2.** $\max\{U(\pi_1),U(\pi_2)\}\ge\frac23U(\pi^*)$.
--
--   Context (pp. 13-14): the interval is normalized to $[0,1]$ with the uniform prior; $\pi^*$ sends two signals with total probabilities $p_1,p_2>0$ and posterior means $\mu_1\le\frac12\le\mu_2$, with $u_1=u(\mu_1)\ge u_2=u(\mu_2)\ge0$, so $U(\pi^*)=p_1u_1+p_2u_2$ (3); $\pi_1=[0,2\mu_1]\cup[2\mu_1,2\mu_2-2\mu_1]\cup[2\mu_2-2\mu_1,1]$ if $2\mu_1<\mu_2$ and $\pi_1=[0,2\mu_1]\cup[2\mu_1,1]$ otherwise (4); $\pi_2=[0,2\mu_2-1]\cup[2\mu_2-1,1]$ (5). $U(\pi_1)$, $U(\pi_2)$ are the uniform-prior utilities of these interval partitions: each interval contributes its length times $u$ of its midpoint.
--
--   Differences from the source:
--   - generalization: π* the optimal policy restricted to a normalized bi-pooling interval → any 2-signaling scheme on [0,1] under the uniform prior whose two signals have positive probability; reason: the proof (Appendix A.2) uses only Bayes plausibility and Claim A.1; the paper's π* is one instance
--   - generalization: μ_1 ∈ [0, 1/2), μ_2 ∈ (1/2, 1] → μ_1 ≤ 1/2 ≤ μ_2; reason: also covers μ_1 = μ_2 = 1/2, the range of the min-max inequality on p. 14
--   - encoding: U(π_1), U(π_2) of the partitional policies (4), (5) → unifPartUtil u of their cut points: Σ (length) · u(midpoint); reason: under the uniform prior an interval signal has probability its length and posterior mean its midpoint
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Lemma 3.2, p. 14 (PDF 15); proof in Appendix A.2

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

/-- **Lemma 3.2** (arXiv:2508.14196v4, p. 14; proof in Appendix A.2). Normalized bi-pooling interval
`[0, 1]` with the uniform prior; `π*` sends two signals with probabilities `p_1, p_2 > 0` and
posterior means `μ_1 ≤ 1/2 ≤ μ_2`, and `u_1 = u(μ_1) ≥ u_2 = u(μ_2)`. With
`π_1 = [0, 2μ_1] ∪ [2μ_1, 2μ_2 - 2μ_1] ∪ [2μ_2 - 2μ_1, 1]` if `2μ_1 < μ_2` and
`π_1 = [0, 2μ_1] ∪ [2μ_1, 1]` otherwise (eq. (4)), and `π_2 = [0, 2μ_2 - 1] ∪ [2μ_2 - 1, 1]`
(eq. (5)): `max{U(π_1), U(π_2)} ≥ (2/3) U(π*)`.

**Formalization Note.** `U(π_1)`, `U(π_2)` are the uniform-prior utilities of these interval
partitions (`unifPartUtil`: each interval contributes its length times `u` of its midpoint).
`π*` is any two-signal scheme on `[0, 1]` (the paper's optimal policy restricted to the
normalized interval is one). -/
theorem lemma_3_2 (u : ℝ → ℝ) (hu : IsUtility stateInterval u) (π : Scheme ℝ 2)
    (hp₁ : 0 < sigProb unifUnit π 0) (hp₂ : 0 < sigProb unifUnit π 1)
    (hμ₁ : postMean unifUnit π 0 ≤ 1 / 2) (hμ₂ : 1 / 2 ≤ postMean unifUnit π 1)
    (hu₁₂ : u (postMean unifUnit π 1) ≤ u (postMean unifUnit π 0)) :
    (2 / 3 : ℝ) * expUtil unifUnit u π ≤
      max (if 2 * postMean unifUnit π 0 < postMean unifUnit π 1 then
            unifPartUtil u [0, 2 * postMean unifUnit π 0,
              2 * postMean unifUnit π 1 - 2 * postMean unifUnit π 0, 1]
          else unifPartUtil u [0, 2 * postMean unifUnit π 0, 1])
        (unifPartUtil u [0, 2 * postMean unifUnit π 1 - 1, 1]) := by sorry

end ExplainInfoDesign
