-- Prove2me | Theorems.hex_15.hex_b8.Thm_PersuadeLearn_interval_dominates
-- name    : PersuadeLearn.interval_dominates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:40:40.234908+00:00
-- url     : https://prove2.me/theorems/15b828a6-f3ed-5431-aae6-99f978927ad2
-- title:
--   Theorem 1, measure form: interval policies match the stopping masses of any policy
-- statement:
--   Let $X=(X_t)_{t=1}^T$ be a Blackwell order preserving Markovian martingale on $[0,1]$ (Definition 1, with versions as in footnote 6) with initial law $\mu_1$, transition kernels $\sigma_t$ and horizon $T\in\mathbb N\cup\{\infty\}$, and let $0<l<1$ be the adoption threshold with $\pi=\int x\,d\mu_1<l$.
--
--   For every feasible mass-elimination sequence $(\mu'_t,\nu'_t)_{t=1}^T$ (Lemma 1: $\mu'_1=\mu_1$, $\nu'_t\le\mu'_t$, $\bar\nu'_t\ge l$, $\mu'_{t+1}=\sigma_t\circ(\mu'_t-\nu'_t)$) there is a feasible *interval* sequence $(\mu_t,\nu_t)_{t=1}^T$ — every $\nu_t$ is an interval measure of $\mu_t$ with $\bar\nu_t=l$ — that eliminates the same mass in every period:
--
--   $$|\nu_t| = |\nu'_t| \qquad (1\le t\le T).$$
--
--   This is the core of the proof of Theorem 1 (p. 18): "for every policy there exists an interval policy that achieves at least the same utility for the sender". In particular, for any weights, the value $\sum_t |\nu_t| w_t$ of the interval policy equals that of the given policy, so the supremum in (2) may be taken over interval policies.
--
--   **Formalization Note.** The incentive constraint is read multiplicatively, $\int x\,d\nu'_t\ge l|\nu'_t|$, so the given policy may stop measures whose mean exceeds $l$; the statement covers this case as well (the printed proof treats stopped measures of mean exactly $l$).
-- source:
--   Arieli, Babichenko, Shaiderman, Shi, Persuading while Learning, arXiv:2407.13964v1, Section 3.1, proof of Theorem 1, pp. 18–19 (the induction producing an interval policy with |ν_t| = |ν'_t|).

import Mathlib
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
import Definitions.hex_ee.hex_84.Def_PersuadeLearn_BlackwellPreserving

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

theorem interval_dominates (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ₁ : Measure Belief)
    [IsProbabilityMeasure μ₁] (hπ : firstMoment μ₁ < l) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (hσ : IsMartingaleKernels T σ)
    (hBOP : IsBlackwellPreservingMartingale μ₁ σ T) (μ' ν' : ℕ → Measure Belief)
    (h : IsFeasibleSeq l μ₁ σ T μ' ν') :
    ∃ μ ν : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ ν ∧ IsIntervalSeq l T μ ν ∧
      ∀ t, InHorizon T t → mass (ν t) = mass (ν' t) := by sorry

end PersuadeLearn
