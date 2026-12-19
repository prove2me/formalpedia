-- Prove2me | Theorems.hex_43.hex_58.Thm_PriorAgnosticAgg_RegGen_average_prior_eq
-- name    : PriorAgnosticAgg.RegGen_average_prior_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:23:23.915728+00:00
-- url     : https://prove2.me/theorems/4358df6b-8a2f-5e28-9f30-15909e8284d2
-- title:
--   Average Prior on general structures: $R_{\mathrm{Gen}}=1/4$
-- statement:
--   **The Average Prior aggregator is minimax-optimal on general information structures.** The Average Prior aggregator of Arieli et al. (2018), listed in Tables 2 and 4, plugs the average report in as the prior estimate of the conditionally independent Bayesian formula:
--   $$f_{\mathrm{AP}}(x_1,x_2)=g\Bigl(\tfrac{x_1+x_2}2,x_1,x_2\Bigr),\qquad g(\mu,x_1,x_2)=\frac{(1-\mu)x_1x_2}{(1-\mu)x_1x_2+\mu(1-x_1)(1-x_2)} .$$
--   At $(x_1,x_2)=(1,1)$ the formula is $\tfrac00$, and we use its limit value $1$. Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast over all state spaces, priors and information structures (Section 4.2). Then
--   $$R_{\mathrm{Gen}}(f_{\mathrm{AP}})=\frac14 .$$
--
--   By Corollary 4.2, $\tfrac14$ is the minimax value over general structures. So the Average Prior aggregator, whose conditionally independent worst case is about $0.031$ (Table 2), loses nothing on general structures. This contrasts with the Heuristic Prior aggregator, whose general worst case is at least $0.2567$.
--
--   **Formalization Note** The aggregator is written as a Lean lambda: the formula above, with the value $1$ at $(1,1)$. Without that case, Lean's convention $0/0=0$ would give $f(1,1)=0$, and two perfectly informed experts would cost regret up to $1$. Elsewhere the lambda agrees with the formula used for the conditionally independent lower bound on the platform. Where that formula reads $\tfrac00$ at $(0,0)$, $(0,1)$ or $(1,0)$, Lean's value $0$ is used. `RegGen f` is valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Section 3.3 / Table 2 (Average Prior aggregator of Arieli et al. 2018: g((x1+x2)/2, x1, x2)), Corollary 4.2 (general structures, minimax 1/4), Lemma 2.1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_average_prior_eq :
    RegGen.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
        x₁ * x₂ * (1 - (x₁ + x₂) / 2) /
          (x₁ * x₂ * (1 - (x₁ + x₂) / 2) + (1 - x₁) * (1 - x₂) * ((x₁ + x₂) / 2))) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
