-- Prove2me | Theorems.hex_2e.hex_66.Thm_BOLDSelect_Balance_limit_alloc_optimal
-- name    : BOLDSelect.Balance.limit_alloc_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:53:20.110186+00:00
-- url     : https://prove2.me/theorems/2e665d6b-71ae-57a7-8435-a99d1b7c7026
-- title:
--   Limits of BOLD's proportions at which (12)–(13) tend to 1 are optimal allocations
-- statement:
--   Allocations at which the BOLD statistics balance in the limit are optimal for the static problem (2).
--
--   Let the sampling families satisfy the standing parameter-space convention and Assumptions 1–2, with distinct means and a unique best alternative $x^*$. Let $N^n$ be count vectors and $\theta^n$ estimates such that, as $n\to\infty$:
--
--   1. $N^n_x/n\to\alpha_x$ for every $x$, where $\alpha_x>0$ and $\sum_x\alpha_x=1$;
--   2. $\theta^n_x\to\mu_x$ for every $x$;
--   3. the left side of (12) tends to $1$:
--   $$\sum_{x\ne x^*}\frac{I_{x^*}(u^n_{x^*,x};\theta^n_{x^*})}{I_x(u^n_{x^*,x};\theta^n_x)}\to1;$$
--   4. the ratios of the pairwise rates (11) tend to $1$: $\Gamma^n_{x^*,y}/\Gamma^n_{x^*,z}\to1$ for all $y,z\ne x^*$.
--
--   Here $u^n_{x^*,x}$ is the root chosen by BOLD. Then $\alpha$ is optimal for problem (2): for every allocation $\beta\ge0$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with
--
--   $$
--   \inf_{v\in[\mu_y,\mu_{x^*}]}\big(\beta_{x^*}I_{x^*}(v;\mu_{x^*})+\beta_yI_y(v;\mu_y)\big)\le
--   \inf_{v\in[\mu_x,\mu_{x^*}]}\big(\alpha_{x^*}I_{x^*}(v;\mu_{x^*})+\alpha_xI_x(v;\mu_x)\big).
--   $$
--
--   This connects the asymptotic statements of Theorems 3–4 (convergence of (12)–(13)) with the static optimality conditions (5)–(6) of Glynn and Juneja (pp. 3370–3371). Any limit of BOLD's empirical allocation along which Theorems 3–4 hold is an optimal static allocation.
--
--   **Formalization Note** The rates are the $[0,\infty]$-valued `rateE`; the infima are over closed intervals as in (4). No uniqueness of the root of (10) is assumed; BOLD's chosen root is `root`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), conditions (5)-(6), pp. 3370-3371; §4, 'BOLD learns the solution to (5)-(6), with probability 1', pp. 3372-3373; Theorems 1-4, pp. 3374-3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem limit_alloc_optimal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hα1 : ∑ x, α x = 1)
    (hN : ∀ x, Tendsto (fun n => (N n x : ℝ) / n) atTop (𝓝 (α x)))
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hb : Tendsto (fun n => balanceSum Fam (N n) (θ n) xstar) atTop (𝓝 1))
    (hr : ∀ y z, y ≠ xstar → z ≠ xstar → Tendsto (fun n =>
      gammaRate Fam (N n) (θ n) xstar y / gammaRate Fam (N n) (θ n) xstar z) atTop (𝓝 1)) :
    ∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x)) := by sorry

end BOLDSelect.Balance
