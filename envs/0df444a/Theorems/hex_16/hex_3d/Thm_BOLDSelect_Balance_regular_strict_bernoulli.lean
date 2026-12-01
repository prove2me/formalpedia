-- Prove2me | Theorems.hex_16.hex_3d.Thm_BOLDSelect_Balance_regular_strict_bernoulli
-- name    : BOLDSelect.Balance.regular_strict_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:23:36.906159+00:00
-- url     : https://prove2.me/theorems/163de437-2ccf-5dc5-ab27-64e5eeb4e82f
-- title:
--   Bernoulli distributions: local regularity and strict monotonicity of $D$
-- statement:
--   Bernoulli sampling distributions satisfy, on the parameter interval $(0,1)$, the two regularity conditions under which the mission's conclusion has been proved (local two-sided linear bounds on $D$, and strict monotonicity of $D$ in $u$).
--
--   Let every alternative have the Bernoulli family: the member with mean parameter $\theta\in[0,1]$ is $\mathrm{Bernoulli}(\theta)=(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$ otherwise. Let $D(u;\theta)=\partial_uI(u;\theta)$. Then:
--
--   1. **Local regularity.** For every $q\in(0,1)$ there are $\rho>0$, $\kappa>0$ and $L$ such that
--
--   $$
--   \kappa\,|v-\theta|\le|D(v;\theta)|\le L\,|v-\theta|\qquad\text{whenever }|\theta-q|<\rho,\ |v-q|<\rho .
--   $$
--
--   2. **Strict monotonicity.** For every $q\in(0,1)$ and all $u<v$ with $(u,q)$ and $(v,q)$ in the effective domain,
--
--   $$
--   D(u;q)<D(v;q).
--   $$
--
--   On $(0,1)^2$ the rate is the binary relative entropy and $D(u;\theta)=\operatorname{logit}u-\operatorname{logit}\theta$, so (1) holds with $\kappa=2$ and $L=2/\rho$, and (2) says that logit is strictly increasing.
--
--   These are the hypotheses `hReg` and `hS` of the platform's corrected main theorem [bold_learns_optimality_conditions_of_regular_strict], with $\Theta_x=(0,1)$. In the source (p. 3371), strict monotonicity is what makes the solution of (10) unique. The remaining gap for Bernoulli is the parameter-space convention, which requires samples to lie in $\Theta_x$; samples equal to $0$ or $1$ do not.
--
--   **Formalization Note** The member is `ENNReal.ofReal (1 - c) • dirac 0 + ENNReal.ofReal c • dirac 1` with `c = max 0 (min 1 θ)`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, p. 3371 (uniqueness of the solution of (10)), and the Bernoulli remark before Assumption 3, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem regular_strict_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ)) :
    (∀ x, ∀ q ∈ Ioo (0 : ℝ) 1, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|) ∧
    (∀ z, ∀ q ∈ Ioo (0 : ℝ) 1, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q) := by sorry

end BOLDSelect.Balance
