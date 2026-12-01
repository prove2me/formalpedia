-- Prove2me | Theorems.hex_30.hex_3b.Thm_BOLDSelect_Balance_assumption1_bernoulli
-- name    : BOLDSelect.Balance.assumption1_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:07:11.284118+00:00
-- url     : https://prove2.me/theorems/303b087b-2ee7-556a-9cb9-3cad9cf67e8e
-- title:
--   Assumption 1 holds for Bernoulli distributions
-- statement:
--   Assumption 1 holds for Bernoulli sampling distributions whenever the intervals $H_x$ lie in $[0,1]$.
--
--   Let every alternative have the Bernoulli family: the member with mean parameter $\theta\in[0,1]$ is $\mathrm{Bernoulli}(\theta)=(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$ otherwise. Let $H_x=[a_x,b_x]$ with $0\le a_x$ and $b_x\le1$. Then for every $x$ and every $\varepsilon>0$,
--
--   $$
--   \inf_{\theta\in H_x,\ |u-\theta|>\varepsilon} I_x(u;\theta)>0
--   \qquad\text{and}\qquad
--   \inf_{\theta\in H_x,\ |u-\theta|>\varepsilon,\ (u,\theta)\in\mathcal D} |D_x(u;\theta)|>0 ,
--   $$
--
--   where $\mathcal D$ is the effective domain. More precisely, the two infima are at least $2\varepsilon^2$ and $2\varepsilon$, because for all such $u,\theta$
--
--   $$
--   I_x(u;\theta)\ge 2(u-\theta)^2
--   \qquad\text{and}\qquad
--   |D_x(u;\theta)|\ge 2|u-\theta| .
--   $$
--
--   The first bound is Pinsker's inequality for Bernoulli laws, and it follows from Hoeffding's lemma $\log(1-\theta+\theta e^{\gamma})\le\theta\gamma+\gamma^2/8$. The second compares the logit increment $D(u;\theta)=\operatorname{logit}u-\operatorname{logit}\theta$ with $u-\theta$.
--
--   The source states that its four assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373), and names Bernoulli distributions explicitly for Assumption 3 (p. 3374). This theorem supplies Assumption 1 for that family.
--
--   **Formalization Note** The member is `ENNReal.ofReal (1 - c) • dirac 0 + ENNReal.ofReal c • dirac 1` with `c = max 0 (min 1 θ)`, and the rate is computed from the definition of `rateI`. Outside $[0,1]$ the rate is $+\infty$, so the bound $I\ge2(u-\theta)^2$ holds for every real $u$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumption 1, p. 3373 ("all four can be shown to hold on a variety of useful output distributions"), and the Bernoulli remark before Assumption 3, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem assumption1_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (a b : Fin M → ℝ) (hab : ∀ x, 0 ≤ a x ∧ b x ≤ 1) :
    Assumption1 Fam a b := by sorry

end BOLDSelect.Balance
