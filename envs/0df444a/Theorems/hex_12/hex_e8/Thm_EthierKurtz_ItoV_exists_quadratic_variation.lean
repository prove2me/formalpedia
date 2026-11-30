-- Prove2me | Theorems.hex_12.hex_e8.Thm_EthierKurtz_ItoV_exists_quadratic_variation
-- name    : EthierKurtz.ItoV.exists_quadratic_variation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:44:41.880498+00:00
-- url     : https://prove2.me/theorems/12e82af0-29a7-4cf0-9197-45f7703d83e2
-- title:
--   Quadratic variation of a continuous local martingale
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a complete probability space with a filtration $(\mathcal F_t)_{t\ge0}$ whose initial $\sigma$-algebra contains all $P$-null sets, and let $N$ be a real adapted process with continuous paths which is a local martingale in the sense of Ethier and Kurtz.
--
--   Then there is an adapted process $Q$ whose paths are continuous and nondecreasing with $Q(0)=0$, such that for every $s\ge 0$
--
--   $$
--   \sum_{k=0}^{n-1}\Big(N\Big(\frac{(k+1)s}{n}\Big)-N\Big(\frac{ks}{n}\Big)\Big)^2\ \xrightarrow[n\to\infty]{\ P\ }\ Q(s).
--   $$
--
--   The process $Q=\langle N\rangle$ is the quadratic variation of $N$. Because continuity, monotonicity and $Q(0)=0$ hold for every sample path, $Q$ can be used directly as a Stieltjes integrator path by path, which is how the second-order term of the change of variables formula is expressed.
--
--   **Formalization Note** Convergence in probability is stated with `TendstoInMeasure` along all $n\to\infty$; adaptedness is measurability of each $Q(t)$ with respect to $\mathcal F_t$.
-- source:
--   Ethier & Kurtz (1986), Markov Processes: Characterization and Convergence, Wiley, Ch. 5 (Stochastic Integral Equations), Sec. 2, Theorem 2.9 and its proof, printed p. 287 (https://doi.org/10.1002/9780470316658.ch5); cf. Revuz & Yor, 3rd ed., Ch. IV, Theorem (1.8) (existence of the bracket of a continuous local martingale as a limit in probability of sums of squared increments).

import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem EthierKurtz.ItoV.exists_quadratic_variation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    (N : ℝ≥0 → Ω → ℝ) (hNc : ∀ ω, Continuous (fun t => N t ω)) (hNa : Adapted ℱ N)
    (hNl : EthierKurtz.IsSourceLocalMartingale P ℱ N) :
    ∃ Q : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => Q t ω)) ∧ Adapted ℱ Q ∧
      (∀ ω, Monotone (fun t => Q t ω)) ∧ (∀ ω, Q 0 ω = 0) ∧
      ∀ s : ℝ≥0, TendstoInMeasure P (fun (n : ℕ) (ω : Ω) => ∑ k ∈ Finset.range n,
        (N (((k : ℝ≥0) + 1) * s / n) ω - N ((k : ℝ≥0) * s / n) ω) ^ 2) atTop (Q s) := by sorry
