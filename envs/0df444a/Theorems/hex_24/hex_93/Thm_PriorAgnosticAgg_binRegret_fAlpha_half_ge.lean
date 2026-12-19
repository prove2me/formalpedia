-- Prove2me | Theorems.hex_24.hex_93.Thm_PriorAgnosticAgg_binRegret_fAlpha_half_ge
-- name    : PriorAgnosticAgg.binRegret_fAlpha_half_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:40:11.404404+00:00
-- url     : https://prove2.me/theorems/2493a638-f6f3-5e5d-82ce-778161624361
-- title:
--   Figure 1 at $\alpha=1/2$: $f_{1/2}$ has regret $\ge 0.0295$
-- statement:
--   Figure 1 plots the worst-case regret $\mathrm{Reg}_{\Pi^{CI}}[f_\alpha]$ of the log-odds aggregator
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}}$$
--   for every $\alpha\in[0,1]$. The minimum is near $\alpha\approx0.585$, with value $0.025512$. This theorem certifies the point $\alpha=\tfrac12$, where $f_{1/2}$ is the normalized geometric mean of the odds: $f_{1/2}(x,x)=x$ for identical reports.
--
--   Take the state space $\Theta=\{\theta_1,\theta_2\}=\{\tfrac{144}{1105},1\}$ with prior $\Pr[\theta=\theta_2]=\lambda=\tfrac{19}{50}$. Take two conditionally independent experts with identical binary signals, $\Pr[s_i=\mathrm{H}\mid\theta_1]=u=\tfrac{1343680}{4748983}$ and $\Pr[s_i=\mathrm{H}\mid\theta_2]=v=1$. Then
--   $$L(f_{1/2}\mid\Theta,\pi)\;\ge\;0.0295 .$$
--   In particular $\mathrm{Reg}_{\Pi^{CI}}[f_{1/2}]\ge0.0295$, well above the $0.025512$ achieved at $\alpha=0.585$ (Theorem 3.2).
--
--   Together with the companion bound $\mathrm{Reg}_{\Pi^{CI}}[f_1]\ge0.04179$, this shows that the curve of Figure 1 rises on both sides of its minimizer. Too little weight ($\alpha=\tfrac12$) under-reacts when one report is decisive, and too much ($\alpha=1$) double counts the prior.
--
--   **Formalization Note** $L(f\mid\Theta,\pi)$ for binary-signal structures is the mission's definition `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂` (proof of Theorem 3.2, pp. 11-12), and $f_\alpha$ is `fAlpha`. The parameters were chosen so that every report has odds that are rational squares, which makes the computation exact.
-- source:
--   arXiv:2604.24517v2, Section 3.2, Figure 1 (worst-case regret of f_α for α ∈ {0,0.001,...,1}), p. 12; f_α from Definition 3.1, p. 8

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_half_ge :
    (0.0295 : ℝ) ≤ binRegret (fAlpha (1 / 2)) (144 / 1105) 1 (19 / 50) (1343680 / 4748983) 1
      (1343680 / 4748983) 1 := by sorry
end PriorAgnosticAgg
