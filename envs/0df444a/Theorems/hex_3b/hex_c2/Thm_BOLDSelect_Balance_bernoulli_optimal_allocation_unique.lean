-- Prove2me | Theorems.hex_3b.hex_c2.Thm_BOLDSelect_Balance_bernoulli_optimal_allocation_unique
-- name    : BOLDSelect.Balance.bernoulli_optimal_allocation_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:06:32.087456+00:00
-- url     : https://prove2.me/theorems/3bc2c554-24d5-57b0-9d18-c558c5616b73
-- title:
--   Bernoulli families: the optimal allocation of problem (2) is unique
-- statement:
--   For Bernoulli sampling distributions, the optimal allocation of problem (2) is unique.
--
--   Let the alternatives have Bernoulli sampling distributions with success probabilities $\mu_x\in(0,1)$, with rate function the binary Kullback–Leibler divergence $K(v\|\theta)=v\log\frac v\theta+(1-v)\log\frac{1-v}{1-\theta}$. Let $x^*$ be the unique best alternative, and assume there is at least one other alternative. For an allocation $\gamma$ and $x\ne x^*$, the pairwise rate (4) is
--
--   $$
--   \Gamma_x(\gamma)=\inf_{v\in[\mu_x,\mu_{x^*}]}\Big\{\gamma_{x^*}K(v\|\mu_{x^*})+\gamma_xK(v\|\mu_x)\Big\}.
--   $$
--
--   Let $\alpha$ and $\beta$ be positive allocations with total mass $1$, both optimal among positive allocations. That is, each maximises $\min_{x\ne x^*}\Gamma_x$: for every positive $\delta$ with $\sum_x\delta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\delta)\le\Gamma_x(\alpha)$, and likewise for $\beta$. Then
--
--   $$
--   \alpha=\beta .
--   $$
--
--   The source speaks of *the* optimal allocation of problem (2) and characterises it by (5)–(6) (pp. 3370–3371). For Bernoulli families this theorem shows that the optimal allocation is indeed unique.
--
--   **Formalization Note** Rates are written in $[0,\infty]$ with `rateE`, as in `balance_conditions_optimal`. The family is `Fam x θ = ofReal (1 - c) • dirac 0 + ofReal c • dirac 1` with `c = max 0 (min 1 θ)`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), rates (4), optimality conditions (5)-(6) after Glynn and Juneja (2004), pp. 3370-3371.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bernoulli_optimal_allocation_unique {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ01 : ∀ x, 0 < μ x ∧ μ x < 1) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α β : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1) (hne : ∃ x, x ≠ xstar)
    (hoptα : ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (δ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (δ y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)))
    (hoptβ : ∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (δ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (δ y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β x) * rateE Fam x v (μ x))) :
    α = β := by sorry

end BOLDSelect.Balance
