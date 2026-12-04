-- Prove2me | Theorems.hex_48.hex_6d.Thm_BayesOptStop_Scheme_alg2_implementation_noniid
-- name    : BayesOptStop.Scheme.alg2_implementation_noniid
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-03T10:31:42.751944+00:00
-- url     : https://prove2.me/theorems/486da4e4-c0db-50fd-b150-f50a01edaafa
-- title:
--   Implementing Algorithm 2 in the NON-IID model (the machine part of Theorem 3)
-- statement:
--   There is a universal constant $C>0$ such that for every $\varepsilon\in(0,1]$ there is an admissible real-RAM program $P$ with the following property, in the NON-IID model: observations independent given the hidden world; the program is oracle-free and its input memory holds $K,m,n$, $\varepsilon$, the values, the prior and the table of probability mass functions. For every valid instance satisfying the standing assumption, and for $J$ the least index with $\alpha_J \ge 1-\varepsilon/2$, where $\alpha_0 = 1/\min\{n, 2K\}$ and $\alpha_{j+1} = 1/(1+\ln(1/\alpha_j))$:
--
--   1. there are an online policy $A$ that is $\alpha_0$-competitive against the offline maximum, and estimators $E_\ell$ of $Z^{(\ell)}$ ($\ell \ge 0$), each with accuracy $\varepsilon/4$ and failure probability $\varepsilon/(4n)$, such that the expected reward of $P$ is at least the expected reward $r(A_J)$ of level $J$ of Algorithm 2 started from $A$ with these estimators;
--   2. on every path and every tape, $P$ halts within $C\,\big(K m\, 2^{J^2} (n/(\alpha_0\varepsilon))^{J+1}\big)^{C}$ steps.
--
--   This is what the proof of Theorem 3 (Section 3.4.1) needs from the algorithmic side: the baseline algorithm of the model (the paper's route: the better of a uniformly random time and the threshold rule of the world contributing most to the offline optimum), the estimator of Lemma 4 and a program running Algorithm 2. The time bound is in the polynomial form $\mathrm{poly}(2^{j^2}(\cdot)^{j+1})$ of Lemma 4 rather than its explicit form, with $K$ and $m$ only to a fixed power. It contains no analysis of Algorithm 2: together with Lemma 5 (`BayesOptStop.Scheme.lemma_5`) and Lemma 6 (`BayesOptStop.Scheme.lemma_6`) it implies Theorem 3 (`BayesOptStop.Scheme.theorem_3`). It is a decomposition step introduced by solvers, not a numbered statement of the paper.
--
--   **Formalization Note** The statement asks only for an inequality between expected rewards; $A$ and the estimators are existentially quantified and need not be given to the program.
-- source:
--   Bayesian Optimal Stopping: Invincible Prophets and Achievable Philosophers, STOC 2027 submission 287 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/287.pdf), pp. 10, 12, 15, 21, Proof of Theorem 3 (Section 3.4.1), implementation of Algorithm 2 in the NON-IID model.

import Definitions.hex_62.hex_08.Def_BayesOptStop_Scheme_Algorithms
import Definitions.hex_c8.hex_16.Def_BayesOptStop_Scheme_Machine

open MeasureTheory

namespace BayesOptStop.Scheme

theorem alg2_implementation_noniid :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ P : Program, Admissible P ∧ OracleFree P ∧
        ∀ (K m n : ℕ), 0 < K → 0 < m → 0 < n →
        ∀ D : NonIIDData K m n, D.Valid → D.toInstance.Standing →
        ∀ J : ℕ, IsLeast {j : ℕ | 1 - ε / 2 ≤ alphaSeq (1 / ((min n (2 * K) : ℕ) : ℝ)) j} J →
          (∃ A : Policy m n, D.toInstance.PolicyValid A ∧ D.toInstance.Competitive A (1 / ((min n (2 * K) : ℕ) : ℝ)) D.toInstance.pathMax ∧
            ∃ E : ℕ → Estimator m n,
              (∀ ℓ, D.toInstance.EstimatorGuarantee (E ℓ) (D.toInstance.Zseq (1 / ((min n (2 * K) : ℕ) : ℝ)) ℓ) (ε / 4)) ∧
              D.toInstance.reward (D.toInstance.alg2 A (1 / ((min n (2 * K) : ℕ) : ℝ)) E J) ≤ D.toInstance.programReward P Oracle.zero (D.input ε)) ∧
          ∀ (ω : Fin n → Fin m) (u : ℕ → ℝ), TapeInSupport u →
            HaltsWithin P (D.toInstance.obsList ω) Oracle.zero (D.input ε) u
              (C * ((K : ℝ) * m * (2 : ℝ) ^ (J ^ 2) * ((n : ℝ) / ((1 / ((min n (2 * K) : ℕ) : ℝ)) * ε)) ^ (J + 1)) ^ C) := by sorry

end BayesOptStop.Scheme
