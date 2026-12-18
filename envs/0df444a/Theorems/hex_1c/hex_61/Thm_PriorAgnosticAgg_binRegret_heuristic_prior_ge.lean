-- Prove2me | Theorems.hex_1c.hex_61.Thm_PriorAgnosticAgg_binRegret_heuristic_prior_ge
-- name    : PriorAgnosticAgg.binRegret_heuristic_prior_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:47:14.920453+00:00
-- url     : https://prove2.me/theorems/1c61863a-5488-5e9c-8e40-ecfb5aa98e1e
-- title:
--   Heuristic Prior aggregator has worst-case regret above $0.03028$ (Table 2)
-- statement:
--   The Heuristic Prior scheme of Arieli et al. (2018), the state of the art in the known-state setting, outputs the Bayesian forecast $g(\hat p(x_1,x_2),x_1,x_2)$. Here
--   $$g(\mu,x_1,x_2)=\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu},\qquad \hat p(x_1,x_2)=0.49(x_1+x_2)+0.02\cdot\mathbb 1[x_1+x_2>1].$$
--
--   Consider the unknown state space $\Theta=\{\tfrac{19}{100},1\}$ with prior $\Pr[\theta=1]=\tfrac{19}{40}$. The experts have conditionally independent binary signals:
--   1. expert 1 has $\Pr[s_1=1\mid\theta_1]=\tfrac{7}{25}$ and $\Pr[s_1=1\mid\theta_2]=1$;
--   2. expert 2 has $\Pr[s_2=1\mid\theta_1]=\tfrac{18}{25}$ and $\Pr[s_2=1\mid\theta_2]=0$.
--
--   On this structure the Heuristic Prior aggregator has regret
--   $$L(f\mid\Theta,\pi)\ \ge\ 0.03028 .$$
--   Hence its worst-case regret in the unknown-state-space setting is at least $0.03028$. This agrees with the value $0.0303$ in Table 2, and is strictly larger than the $0.025512$ guaranteed by $f_{0.585}$ (Theorem 3.2).
-- source:
--   arXiv:2604.24517v2, Table 2 and footnote 4, pp. 12-13 (Heuristic Prior, worst-case regret 0.0303; heuristic p(x1,x2) = 0.49(x1+x2) + 0.02 I(x1+x2>1))

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_heuristic_prior_ge :
    (3028 : ℝ) / 100000 ≤ binRegret (fun x₁ x₂ =>
        let μ : ℝ := 0.49 * (x₁ + x₂) + 0.02 * (if 1 < x₁ + x₂ then 1 else 0)
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      (19/100) 1 (19/40) (7/25) 1 (18/25) 0 := by sorry
end PriorAgnosticAgg
