-- Prove2me | Theorems.hex_2c.hex_d7.Thm_PriorAgnosticAgg_RegGen_kong_eq_quarter_iff
-- name    : PriorAgnosticAgg.RegGen_kong_eq_quarter_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:24:59.710007+00:00
-- url     : https://prove2.me/theorems/2cd7814b-4a01-5d4b-8f72-b2910e212232
-- title:
--   $R_{\mathrm{Gen}}(f^{\hat\lambda}_{\mathrm{ap}})=1/4\iff\hat\lambda\ge\tfrac12$ (Kong et al.)
-- statement:
--   **Exactly which Kong et al. aggregators are minimax-optimal on general information structures.** For $\hat\lambda\le1$ let $f^{\hat\lambda}_{\mathrm{ap}}$ be the aggregator of Eqn. (7),
--   $$f^{\hat\lambda}_{\mathrm{ap}}(x_1,x_2)=\frac{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2}{(1-\hat\mu)^{2\hat\lambda-1}x_1x_2+\hat\mu^{2\hat\lambda-1}(1-x_1)(1-x_2)},\qquad\hat\mu=\frac{x_1+x_2}2,$$
--   with the boundary value $f(1,1)=1$. Let $R_{\mathrm{Gen}}$ be the worst-case expected squared regret over all binary-state information structures (Section 4.2). Then
--   $$R_{\mathrm{Gen}}\bigl(f^{\hat\lambda}_{\mathrm{ap}}\bigr)=\frac14\iff\hat\lambda\ge\frac12 .$$
--   Since $\tfrac14$ is the minimax value (Corollary 4.2), the family is general-minimax on $[\tfrac12,1]$; this includes Table 2's tuned $\hat\lambda=0.8$. For $\hat\lambda<\tfrac12$ it is strictly suboptimal.
--
--   **Formalization Note** The power is `Real.rpow`; the hypothesis $\hat\lambda\le1$ is Kong et al.'s parameter range.
-- source:
--   arXiv:2604.24517v2, Eqn. (7) and Table 2 (Kong et al. 2024, lambda in [0,1]), Section 4.2 and Corollary 4.2

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_kong_eq_quarter_iff (l : ℝ) (hl : l ≤ 1) :
    RegGen.{u} (fun x₁ x₂ : ℝ => if x₁ = 1 ∧ x₂ = 1 then 1 else
      (1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ /
        ((1 - (x₁ + x₂) / 2) ^ (2 * l - 1) * x₁ * x₂ + ((x₁ + x₂) / 2) ^ (2 * l - 1) * (1 - x₁) * (1 - x₂)))
      = ((1 / 4 : ℝ) : EReal) ↔ 1 / 2 ≤ l := by sorry
end PriorAgnosticAgg
