-- Prove2me | Theorems.hex_31.hex_8d.Thm_IdentityTesting39_ExactRadius_up_poisson_stats
-- name    : IdentityTesting39.ExactRadius.up_poisson_stats
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:10.758874+00:00
-- url     : https://prove2.me/theorems/318da5e7-63b0-55da-90df-2f194c3edf7e
-- title:
--   Means and variances of the statistics $L$, $Q$, $V$ under independent Poisson counts
-- statement:
--   Let $\iota$ be a finite label set, $n\ge0$, $p=(p_i)$ with $p_i\ge0$, and let $q,a,b\in\mathbb R^\iota$ be arbitrary. Let $X=(X_i)_{i\in\iota}$ have independent coordinates $X_i\sim\mathrm{Poi}(np_i)$, and put
--
--   $$L=\sum_i a_i(X_i-nq_i),\qquad Q=\sum_i b_i\bigl[(X_i-nq_i)^2-X_i\bigr],\qquad V=\sum_i a_i^2X_i.$$
--
--   Then $L,Q,V$ have finite second moments, and
--
--   1. $\mathbb E L=n\sum_i a_i(p_i-q_i)$ and $\operatorname{Var}L=n\sum_i a_i^2p_i$;
--   2. $\mathbb E Q=n^2\sum_i b_i(p_i-q_i)^2$ and $$\operatorname{Var}Q=2n^2\sum_i b_i^2p_i^2+4n^3\sum_i b_i^2p_i(p_i-q_i)^2;$$
--   3. $\mathbb E V=n\sum_i a_i^2p_i$ and $\operatorname{Var}V=n\sum_i a_i^4p_i$.
--
--   These are the moment identities behind the Chebyshev and Markov bounds of the three-statistic test in §4; in particular $\mathbb E V=\operatorname{Var}L$, which is why $V$ monitors the variance of the linear statistic.
--
--   **Formalization Note** The product law is `poissonExperiment n p`, a product of Mathlib Poisson measures with rates $\max(np_i,0)$.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §4 (printed pp.5–6, PDF pp.6–7): statistics L, Q, V and the display for Var_p Q; Appendix C.2 (printed p.19): 'The Poisson variance formula follows by expanding factorial moments E(X)_l=(np)^l for l≤4'

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §4, printed p.5 / PDF p.6 and Appendix C.2 (printed p.19): Poisson moments of L, Q, V. -/
theorem up_poisson_stats {ι : Type} [Fintype ι] (n : ℝ) (p q a b : ι → ℝ)
    (hn : 0 ≤ n) (hp : ∀ i, 0 ≤ p i) :
    MemLp (linearStatistic q a n) 2 (poissonExperiment n p) ∧
    MemLp (quadraticStatistic q b n) 2 (poissonExperiment n p) ∧
    MemLp (varianceStatistic a) 2 (poissonExperiment n p) ∧
    (∫ X, linearStatistic q a n X ∂poissonExperiment n p) = n * ∑ i, a i * (p i - q i) ∧
    variance (linearStatistic q a n) (poissonExperiment n p) = n * ∑ i, (a i)^2 * p i ∧
    (∫ X, quadraticStatistic q b n X ∂poissonExperiment n p) =
      n^2 * ∑ i, b i * (p i - q i)^2 ∧
    variance (quadraticStatistic q b n) (poissonExperiment n p) =
      2*n^2*(∑ i, (b i)^2*(p i)^2) + 4*n^3*(∑ i, (b i)^2*p i*(p i-q i)^2) ∧
    (∫ X, varianceStatistic a X ∂poissonExperiment n p) = n * ∑ i, (a i)^2 * p i ∧
    variance (varianceStatistic a) (poissonExperiment n p) = n * ∑ i, (a i)^4 * p i := by sorry

end IdentityTesting39.ExactRadius
