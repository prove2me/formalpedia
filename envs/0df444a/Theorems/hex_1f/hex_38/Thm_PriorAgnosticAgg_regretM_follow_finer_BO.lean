-- Prove2me | Theorems.hex_1f.hex_38.Thm_PriorAgnosticAgg_regretM_follow_finer_BO
-- name    : PriorAgnosticAgg.regretM_follow_finer_BO
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:22:28.635571+00:00
-- url     : https://prove2.me/theorems/1f38e07f-07b2-559d-b942-6472714d6999
-- title:
--   Blackwell-ordered experts with known marginals: following the finer expert gives zero regret
-- statement:
--   Consider an aggregator that knows the two experts' marginal forecast distributions $P_1,P_2$. It follows the expert whose forecasts have the larger second moment:
--   $$g(P_1,P_2)(x_1,x_2)=\begin{cases}x_1,&\text{if }\int x^2\,dP_2\le\int x^2\,dP_1,\\ x_2,&\text{otherwise.}\end{cases}$$
--
--   Let $(\Theta,\pi)$ be any instance (any state space $\{\theta_1\le\theta_2\}\subset[0,1]$, arbitrary signal spaces and an arbitrary prior) whose information structure is Blackwell-ordered. That is, one expert's signal is sufficient for the pair of signals. Then
--   $$L\big(g(P_1^\pi,P_2^\pi)\mid\Theta,\pi\big)=0 .$$
--
--   This makes precise the remark at the beginning of Section 5. In Blackwell-ordered settings, knowledge of the marginal forecast distributions lets the aggregator identify the better-informed expert, here through the dispersion of its forecasts, and follow it with zero regret. By contrast, Corollary 4.1 shows a positive minimax regret for Blackwell-ordered structures when only the reports are observed.
--
--   **Formalization Note** Ties are harmless: if the second moments are equal, the two reports coincide almost surely, so either choice has zero regret.
-- source:
--   arXiv:2604.24517v2, Section 5 (introductory discussion), p. 19: 'in Blackwell-ordered settings ... the aggregator can identify the better-informed expert by comparing the informativeness implied by their respective marginal forecast distributions ... and then simply follow that expert and get a regret of 0'; Table 1 (Blackwell-ordered, known marginals: 0)

import Mathlib
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u

namespace PriorAgnosticAgg
theorem regretM_follow_finer_BO (I : Instance.{u}) (hBO : I.IsBlackwellOrdered) :
    regretM (fun P₁ P₂ => if ∫ x, x ^ 2 ∂P₂ ≤ ∫ x, x ^ 2 ∂P₁ then (fun x₁ _ => x₁) else (fun _ x₂ => x₂))
      I = 0 := by sorry
end PriorAgnosticAgg
