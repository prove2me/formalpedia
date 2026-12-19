-- Prove2me | Theorems.hex_45.hex_f2.Thm_PriorAgnosticAgg_binRegret_fAlpha_half_known_ge
-- name    : PriorAgnosticAgg.binRegret_fAlpha_half_known_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:43:09.521051+00:00
-- url     : https://prove2.me/theorems/45f28c73-53c4-517c-89dd-6446c4f70660
-- title:
--   Figure 2 at $\alpha=1/2$: with $\Theta=\{0,1\}$, $f_{1/2}$ has regret $\ge 0.02289$
-- statement:
--   Figure 2 plots, for the canonical known state space $\Theta=\{0,1\}$, the worst-case regret $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_\alpha]$ of the log-odds aggregator
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}}$$
--   as $\alpha$ ranges over $[0,1]$. The curve decreases sharply towards its minimum $\approx0.0225986$ near $\alpha\approx0.517$ (Proposition 3.5). This theorem certifies the point $\alpha=\tfrac12$, just left of the minimizer.
--
--   Let $\Theta=\{0,1\}$ with prior $\Pr[\theta=1]=\lambda=\tfrac{361}{482}$. Expert 1 is uninformative: its signal is always H, so it reports the prior mean $\mu=\lambda$. Expert 2 has a binary signal with $\Pr[s_2=\mathrm H\mid\theta=0]=\tfrac{75296}{1252955}$ and $\Pr[s_2=\mathrm H\mid\theta=1]=\tfrac{87042176}{93453875}$, so its reports are $\tfrac{1156}{1181}$ and $\tfrac{49}{274}$. Then
--   $$L(f_{1/2}\mid\{0,1\},\pi)\;\ge\;0.02289 .$$
--   In particular $\mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f_{1/2}]\ge0.02289$, strictly above the value $0.022599$ achieved by $f_{0.5168}$ (Proposition 3.5).
--
--   The adversary exploits a structure in which the second expert is fully informative relative to the first, so the Bayesian forecast is simply $x_2$. Because $f_{1/2}$ averages log-odds, it pulls $x_2$ back halfway towards the prior.
--
--   **Formalization Note** $L(f\mid\Theta,\pi)$ for binary-signal structures is the mission's definition `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂` (here $\theta_1=0$, $\theta_2=1$, $u_1=v_1=1$), and $f_\alpha$ is `fAlpha`. The parameters were chosen so that all reports have odds that are rational squares, which makes $f_{1/2}$ rational.
-- source:
--   arXiv:2604.24517v2, Section 3.3, Figure 2 (sensitivity of the known-{0,1} worst-case regret of f_α to α), pp. 15-16; f_α from Definition 3.1, p. 8

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_half_known_ge :
    (0.02289 : ℝ) ≤ binRegret (fAlpha (1 / 2)) 0 1 (361 / 482) 1 1 (75296 / 1252955)
      (87042176 / 93453875) := by sorry
end PriorAgnosticAgg
