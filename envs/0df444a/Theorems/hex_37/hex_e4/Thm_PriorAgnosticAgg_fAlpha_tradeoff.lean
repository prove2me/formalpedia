-- Prove2me | Theorems.hex_37.hex_e4.Thm_PriorAgnosticAgg_fAlpha_tradeoff
-- name    : PriorAgnosticAgg.fAlpha_tradeoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:01:45.830982+00:00
-- url     : https://prove2.me/theorems/37e48750-43d1-50d2-b2c6-55912b841c1e
-- title:
--   No $\alpha$ is near-optimal in both settings: $R_{\mathrm{CI}}(f_\alpha)\ge0.025556$ or $R_{\{0,1\}}(f_\alpha)\ge0.022644$
-- statement:
--   **No single log-odds parameter is near-optimal both with and without knowledge of the state space.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$, $\alpha\in\mathbb R$. Let $R_{\mathrm{CI}}(f)$ be its worst-case expected squared regret over all conditionally independent structures with unknown state space $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$ (Theorem 3.2's benchmark), and $R_{\{0,1\}}(f)$ the same quantity on the known state space $\Theta=\{0,1\}$ (Proposition 3.5's benchmark). Then for every real $\alpha$,
--   $$R_{\mathrm{CI}}(f_\alpha)\ \ge\ 0.025556\qquad\text{or}\qquad R_{\{0,1\}}(f_\alpha)\ \ge\ 0.022644 .$$
--
--   The paper tunes the parameter separately: $\alpha=0.585$ gives $R_{\mathrm{CI}}\le0.025512$ (Theorem 3.2), and $\alpha=0.5168$ gives $R_{\{0,1\}}\le0.022599$ (Proposition 3.5). By this theorem, every $\alpha$ is at least $4.4\cdot10^{-5}$ above one of these two values. So no single parameter attains both, and the two tunings are genuinely different. A practitioner who does not know whether the state space is $\{0,1\}$ must give up about $4.4\cdot10^{-5}$ of worst-case regret in at least one of the two settings.
--
--   **Formalization Note** `RegCI f` and `Reg f C` are the platform's worst-case regrets over conditionally independent instances (respectively instances in the class `C`), valued in `EReal`; $0.025556=\tfrac{6389}{250000}$ and $0.022644=\tfrac{5661}{250000}$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Theorem 3.2 (α=0.585, unknown state space), Proposition 3.5 (α=0.5168, Θ={0,1}), Figures 1 and 2

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem fAlpha_tradeoff (α : ℝ) :
    (((6389/250000 : ℝ)) : EReal) ≤ RegCI.{u} (fAlpha α) ∨
    (((5661/250000 : ℝ)) : EReal) ≤ Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
