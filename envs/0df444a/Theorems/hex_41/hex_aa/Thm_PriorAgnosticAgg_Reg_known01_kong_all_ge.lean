-- Prove2me | Theorems.hex_41.hex_aa.Thm_PriorAgnosticAgg_Reg_known01_kong_all_ge
-- name    : PriorAgnosticAgg.Reg_known01_kong_all_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:48:09.985089+00:00
-- url     : https://prove2.me/theorems/41aaab6d-b31d-5e55-8091-a7855af04fd8
-- title:
--   Known $\{0,1\}$: $\inf_{\hat\lambda\in\mathbb R}R(f^{\hat\lambda}_{\mathrm{ap}})\ge0.0243$
-- statement:
--   **Known state space $\{0,1\}$: Kong et al.'s aggregator has worst-case regret at least $0.0243$ for every real exponent.** For a real parameter $\hat\lambda$ let $f^{\hat\lambda}_{\mathrm{ap}}$ be the Kong et al. (2024) aggregator of Eqn. (7), with prior proxy $\hat\mu=(x_1+x_2)/2$:
--   $$f^{\hat\lambda}_{\mathrm{ap}}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)}.$$
--   Let $R_{\{0,1\}}(f)$ be the worst-case expected squared regret over all priors and all conditionally independent information structures on the known state space $\Theta=\{0,1\}$ (the benchmark of Proposition 3.5 and Table 4). Then
--   $$\inf_{\hat\lambda\in\mathbb R}R_{\{0,1\}}\bigl(f^{\hat\lambda}_{\mathrm{ap}}\bigr)\ \ge\ \frac{243}{10000}=0.0243 .$$
--
--   Section 3.2 reports that over the grid $\hat\lambda\in[0,1]$ the best choice is $\hat\lambda=1$, with worst-case regret $0.0260$ (Table 4). Numerically, exponents slightly above the paper's range do better, about $0.0247$ near $\hat\lambda\approx1.1$. This theorem shows that no real exponent brings the family below $0.0243$. That is still about $1.7\cdot10^{-3}$ above $f_{0.5168}$ (worst-case regret $\le0.022599$, Proposition 3.5) and above the Arieli et al. lower bound $\frac{5\sqrt5-11}{8}\approx0.022542$.
--
--   **Formalization Note** `Reg f C` is the platform's worst-case regret over instances in the class `C`, valued in `EReal`. Real powers use Lean's `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator), Section 3.2 paragraph "Compare to other aggregation schemes" and Table 4 (known state space {0,1})

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg_known01_kong_all_ge :
    (((243/10000 : ℝ)) : EReal) ≤
      ⨅ l : ℝ, Reg.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
