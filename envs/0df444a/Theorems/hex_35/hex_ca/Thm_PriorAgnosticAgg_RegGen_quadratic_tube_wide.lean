-- Prove2me | Theorems.hex_35.hex_ca.Thm_PriorAgnosticAgg_RegGen_quadratic_tube_wide
-- name    : PriorAgnosticAgg.RegGen_quadratic_tube_wide
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:28:51.44683+00:00
-- url     : https://prove2.me/theorems/35ca3f93-e4c9-504c-9e78-f22b79eabf54
-- title:
--   Wider quadratic tube: $|f-A|\le0.47(x_1-x_2)^2$ implies general-minimax
-- statement:
--   **A wider quadratic tube around the arithmetic mean.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Every measurable $f$ with
--   $$\Bigl|f(x_1,x_2)-\frac{x_1+x_2}2\Bigr|\ \le\ \frac{47}{100}\,(x_1-x_2)^2\qquad\text{on }[0,1]^2$$
--   satisfies $R_{\mathrm{Gen}}(f)=\tfrac14$.
--
--   This improves the tube constant $\tfrac25$ to $0.47$. Combined with the fact that $A\pm\kappa(x_1-x_2)^2$ fails for $\kappa\ge0.63$, the optimal two-sided tube constant lies in $[0.47,0.63]$. Any aggregator that agrees with the arithmetic mean up to this second-order correction, for instance one that pushes towards or away from the more confident expert by at most $0.47(x_1-x_2)^2$, is as robust as the best possible aggregator.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_quadratic_tube_wide (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (htube : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      |f x₁ x₂ - (x₁ + x₂) / 2| ≤ 47 / 100 * (x₁ - x₂) ^ 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
