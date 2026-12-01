-- Prove2me | Theorems.hex_10.hex_60.Thm_BOLDSelect_Balance_bold_sampling_gaps_of_consistent_strict
-- name    : BOLDSelect.Balance.bold_sampling_gaps_of_consistent_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:48:25.668177+00:00
-- url     : https://prove2.me/theorems/10601548-8f37-5e4b-ac71-42b29289fc1f
-- title:
--   Every suboptimal alternative is sampled in every window $[(1-\varepsilon)n,n]$ (strictly convex rates)
-- statement:
--   This is a pathwise $o(n)$ form of the sampling-gap bounds used in the paper's proof of Theorem 4: every suboptimal alternative is sampled at least once in every window $[(1-\varepsilon)n,n]$ for large $n$.
--
--   Consider one sample path of BOLD with $M>2$ alternatives, true means $\mu_x$ (distinct, best alternative $x^*$, each $\mu_x$ interior to $H_x$), a parameter space $\Theta$, and Assumptions 1-3. Assume:
--
--   1. along the path, the running averages of the observations of each alternative converge to its mean (law of large numbers);
--   2. every alternative is sampled infinitely often (consistency);
--   3. for each $z$ and $q\in\Theta_z$, $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain (strict convexity of the rate functions).
--
--   Then for every suboptimal $z\neq x^*$ and every $\varepsilon>0$, for all sufficiently large $n$,
--   $$
--   \exists\,t\in[(1-\varepsilon)n,\,n]:\qquad x^t=z .
--   $$
--
--   The paper bounds the number of samples of $x^*$, and of any other $y$, between two samples of $z$ by $O(\sqrt{n\log\log n})$, and uses this to show that the ratios $\Gamma^n_{x^*,y}/\Gamma^n_{x^*,z}$ change by vanishing increments. The $o(n)$ form here is what the law of large numbers yields. Combined with the individual-balance reduction, it gives Theorem 4.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, discussion of the proof of Theorem 4, p. 3375 (bullets: samples of x* and of any y != z between two samples of a fixed z != x* are O(sqrt(n loglog n))). Pathwise o(n) version; strict convexity is an added hypothesis.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_sampling_gaps_of_consistent_strict
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    ∀ z : Fin M, z ≠ xstar → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t = z := by sorry

end BOLDSelect.Balance
