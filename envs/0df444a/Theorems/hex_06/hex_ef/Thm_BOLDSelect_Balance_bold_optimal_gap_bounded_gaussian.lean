-- Prove2me | Theorems.hex_06.hex_ef.Thm_BOLDSelect_Balance_bold_optimal_gap_bounded_gaussian
-- name    : BOLDSelect.Balance.bold_optimal_gap_bounded_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:31:17.561706+00:00
-- url     : https://prove2.me/theorems/06ef2c06-a990-5b84-8dc4-0bcb355d7a79
-- title:
--   Normal case: gaps between samples of the BOLD leader are bounded
-- statement:
--   For normal sampling distributions, once BOLD has a unique leader and all sample sizes grow linearly, the gaps between successive samples of the leader are bounded by a constant.
--
--   Let every alternative $x$ have the normal family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$ with $\lambda_x^2>0$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on an observation path, with sample sizes $N^t_x$ and sample means $\theta^t_x$. Suppose there are an alternative $b$, a constant $c>0$ and a time $n_0\ge1$ such that for every $t\ge n_0$:
--
--   1. $\arg\max_x\theta^t_x=\{b\}$;
--   2. $N^t_x\ge c\,t$ for every alternative $x$.
--
--   Then there is a constant $G\in\mathbb N$ such that, whenever $t_0\ge n_0$ and $x^{t_0}=b$, the alternative $b$ is sampled again at some time $t$ with
--   $$t_0<t\le t_0+G .$$
--
--   In the proof outline of Theorem 3 (p. 3375), the source shows that the number $m$ of periods between two samples of the optimal alternative satisfies $m=O(\sqrt{n\log\log n})$. For normal sampling distributions the bound is uniform: $m=O(1)$. This reflects the source's remark that "the normal case is much easier to handle: for example, the total balance condition (7) has no explicit dependence on the sample means". Under BOLD the hypotheses hold with $b=x^*$ for all large $t$: the leader is eventually the best alternative, and all sample sizes are of the same order (Theorem 2).
--
--   **Formalization Note** The statement is deterministic (pathwise). Variances are nonnegative reals `s x` with `s x ≠ 0`. BOLD runs are `IsBOLD`, and the leader condition is `argmaxSet θ = {b}`. The constant $G=\lceil 2\sum_x\lambda_x^2/(c\lambda_b^2)\rceil+1$ depends only on $c$ and the variances.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outline of Theorem 3, p. 3375 (first bullet: the number m of periods between two samples of x* is O(sqrt(n loglog n))); remark that the normal case is much easier, p. 3375; Figure 1 and condition (12), p. 3372; normal-case form (14), p. 3372

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_optimal_gap_bounded_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (b : Fin M) (c : ℝ) (hc : 0 < c) (n0 : ℕ) (hn0 : 1 ≤ n0)
    (hcond : ∀ t, n0 ≤ t → argmaxSet (sampleMean θ0 w xs t) = {b} ∧
      ∀ x, c * t ≤ sampleCount xs t x) :
    ∃ G : ℕ, ∀ t0, n0 ≤ t0 → xs t0 = b → ∃ t, t0 < t ∧ t ≤ t0 + G ∧ xs t = b := by sorry

end BOLDSelect.Balance
