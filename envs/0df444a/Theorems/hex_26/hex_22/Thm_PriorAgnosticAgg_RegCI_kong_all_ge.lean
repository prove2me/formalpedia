-- Prove2me | Theorems.hex_26.hex_22.Thm_PriorAgnosticAgg_RegCI_kong_all_ge
-- name    : PriorAgnosticAgg.RegCI_kong_all_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:45.5773+00:00
-- url     : https://prove2.me/theorems/2622a23f-729d-5555-a3dd-6071c169eeef
-- title:
--   $\inf_{\hat\lambda\in\mathbb R}R_{\mathrm{CI}}(f^{\hat\lambda}_{\mathrm{ap}})\ge0.0303$
-- statement:
--   **No real exponent makes Kong et al.'s aggregator reach $0.0303$ in the unknown-state setting.** For a real parameter $\hat\lambda$ let $f^{\hat\lambda}_{\mathrm{ap}}$ be the Kong et al. (2024) aggregator of Eqn. (7), with prior proxy $\hat\mu=(x_1+x_2)/2$:
--   $$f^{\hat\lambda}_{\mathrm{ap}}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)}.$$
--   Let $R_{\mathrm{CI}}(f)$ be the worst-case expected squared regret over all priors, all state spaces $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$ and all conditionally independent information structures (Section 2). Then
--   $$\inf_{\hat\lambda\in\mathbb R}R_{\mathrm{CI}}\bigl(f^{\hat\lambda}_{\mathrm{ap}}\bigr)\ \ge\ \frac{303}{10000}=0.0303 .$$
--
--   The source grid-searches $\hat\lambda\in[0,1]$ (Section 3.3, Table 2). This result shows that extending the search to all real exponents ($\hat\lambda>1$ over-weights the prior correction, $\hat\lambda<0$ reverses it) cannot bring the family below $0.0303$. So in the unknown-state setting the whole Kong et al. family stays above the paper's $f_{0.585}$ (worst-case regret $\le0.025512$, Theorem 3.2) by at least $4.7\cdot10^{-3}$.
--
--   **Formalization Note** `RegCI f` is the platform's worst-case regret over conditionally independent instances, valued in `EReal`. Real powers use Lean's `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) (Kong et al. 2024 aggregator), Section 3.3 and Table 2

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_kong_all_ge :
    (((303/10000 : ℝ)) : EReal) ≤
      ⨅ l : ℝ, RegCI.{u} (fun x₁ x₂ : ℝ =>
          (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
          ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ +
            ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂))) := by sorry
end PriorAgnosticAgg
