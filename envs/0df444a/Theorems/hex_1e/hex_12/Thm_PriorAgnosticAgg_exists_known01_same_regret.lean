-- Prove2me | Theorems.hex_1e.hex_12.Thm_PriorAgnosticAgg_exists_known01_same_regret
-- name    : PriorAgnosticAgg.exists_known01_same_regret
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:05:27.717986+00:00
-- url     : https://prove2.me/theorems/1e12064a-16de-5124-ada9-cedfcf6692b8
-- title:
--   Every instance has a $\{0,1\}$-state instance with the same regret for every aggregator
-- statement:
--   For every instance $(\Theta,\pi)$ with $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$ and arbitrary measurable signal spaces, there is an instance $(\{0,1\},\pi')$ with the following properties:
--   1. its state space is the known space $\{0,1\}$ and its signal spaces are those of $\pi$;
--   2. if $\pi$ is Blackwell-ordered, so is $\pi'$;
--   3. for every Borel measurable aggregation function $f:[0,1]^2\to[0,1]$,
--   $$L(f\mid\{0,1\},\pi')=L(f\mid\Theta,\pi).$$
--
--   One such $\pi'$ keeps the law of the signal profile $s=(s_1,s_2)$ and draws the new state $\theta'=1$ with conditional probability $f^{\mathrm{Bayes}}_\pi(s)=\mathbb E_\pi[\theta\mid s]$. Then every report $x_i=\mathbb E[\theta'\mid s_i]=\mathbb E_\pi[\theta\mid s_i]$ and the omniscient forecast $\mathbb E[\theta'\mid s]=f^{\mathrm{Bayes}}_\pi(s)$ are unchanged, so by Lemma 2.1 the regrets coincide.
--
--   This makes precise the paper's observation for Blackwell-ordered structures (proof of Corollary 4.1: the relevant quantities depend "solely on the joint distribution of the experts' forecasts", the feasible forecast laws being the same "regardless of the underlying state values"). The same holds for general structures (Corollary 4.2). The construction does not preserve conditional independence, consistent with the strict separation between the known- and unknown-state settings under conditional independence (Theorem 3.4).
--
--   **Formalization Note** Instances are the mission's `Instance` structure; the Blackwell order is `IsBlackwellOrdered`.
-- source:
--   arXiv:2604.24517v2, proof of Corollary 4.1 (upper bound, paragraph after Eq. (8), p. 18) and Corollary 4.2 (p. 19); Section 1.1 (p. 3)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u

namespace PriorAgnosticAgg
theorem exists_known01_same_regret (I : Instance.{u}) :
    ∃ J : Instance.{u}, J.θ₁ = 0 ∧ J.θ₂ = 1 ∧ (I.IsBlackwellOrdered → J.IsBlackwellOrdered) ∧
      ∀ f : ℝ → ℝ → ℝ, IsAggFn f → Measurable (Function.uncurry f) → regret f J = regret f I := by sorry
end PriorAgnosticAgg
