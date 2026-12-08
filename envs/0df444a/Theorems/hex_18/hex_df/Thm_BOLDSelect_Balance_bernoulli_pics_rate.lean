-- Prove2me | Theorems.hex_18.hex_df.Thm_BOLDSelect_Balance_bernoulli_pics_rate
-- name    : BOLDSelect.Balance.bernoulli_pics_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:57:09.217787+00:00
-- url     : https://prove2.me/theorems/18df90d4-1fda-5b69-b3b8-d6605a9adf39
-- title:
--   Bernoulli PICS rate (1): $-\frac1n\log P(\mathrm{IS}_n)\to\min_x[\alpha_{x^*}K(u_x\|p_{x^*})+\alpha_xK(u_x\|p_x)]$
-- statement:
--   **Rate of the probability of incorrect selection for Bernoulli systems (equation (1) for Bernoulli outputs).**
--
--   Consider $M$ Bernoulli systems: observations $W_{x,k}\sim\mathrm{Bernoulli}(p_x)$ are mutually independent, with $0<p_x<1$, and system $x^*$ has the largest success probability, $p_x\le p_{x^*}$ for all $x$. Let the static sample counts satisfy $N^n_x/n\to\alpha_x>0$. For each $x\ne x^*$ let $u_x\in(0,1)$ be defined by
--   $$(\alpha_{x^*}+\alpha_x)\operatorname{logit}u_x=\alpha_{x^*}\operatorname{logit}p_{x^*}+\alpha_x\operatorname{logit}p_x,\qquad\operatorname{logit}t=\log\frac t{1-t}.$$
--   Then the probability of incorrect selection $\mathrm{IS}_n=\{\exists x\ne x^*:\theta^n_{x^*}\le\theta^n_x\}$ satisfies
--   $$-\frac1n\log P(\mathrm{IS}_n)\ \longrightarrow\ \min_{x\ne x^*}\Big[\alpha_{x^*}K(u_x\,\|\,p_{x^*})+\alpha_xK(u_x\,\|\,p_x)\Big],$$
--   where $K(u\|p)=u\log\frac up+(1-u)\log\frac{1-u}{1-p}$ is the Bernoulli Kullback–Leibler divergence.
--
--   This is equation (1) of p. 3369 for Bernoulli outputs. The exponent is the objective $\Gamma(\alpha;\mu)$ of the allocation problem (2), with each pairwise rate $\Gamma_x$ given by (4) at its minimizer $u_x$. Bernoulli outputs are one of the distributional families the paper mentions on p. 3372.
--
--   **Formalization Note.** The Bernoulli$(p)$ law is $(1-p)\delta_0+p\delta_1$, the probability is `P.real`, and the minimum is an infimum over `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369, eq. (1) (rate of the probability of incorrect selection) combined with eqs. (3)-(4) and (9), p. 3370, instantiated for Bernoulli outputs (p. 3372)

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem bernoulli_pics_rate {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1)
    (hF : ∀ x, F x = ENNReal.ofReal (1 - p x) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (p x) • Measure.dirac (1 : ℝ))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hbest : ∀ x, x ≠ xstar → p x ≤ p xstar)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (u : Fin M → ℝ) (hu : ∀ x, 0 < u x ∧ u x < 1)
    (hroot : ∀ x, x ≠ xstar → (α xstar + α x) * Real.log (u x / (1 - u x)) =
      α xstar * Real.log (p xstar / (1 - p xstar)) + α x * Real.log (p x / (1 - p x))) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n ≤
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (α xstar * (u x * Real.log (u x / p xstar) +
            (1 - u x) * Real.log ((1 - u x) / (1 - p xstar))) +
          α x * (u x * Real.log (u x / p x) + (1 - u x) * Real.log ((1 - u x) / (1 - p x)))))) := by sorry

end BOLDSelect.Balance
