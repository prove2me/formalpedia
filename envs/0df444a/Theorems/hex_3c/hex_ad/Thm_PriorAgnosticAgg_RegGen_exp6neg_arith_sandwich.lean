-- Prove2me | Theorems.hex_3c.hex_ad.Thm_PriorAgnosticAgg_RegGen_exp6neg_arith_sandwich
-- name    : PriorAgnosticAgg.RegGen_exp6neg_arith_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:00:35.370659+00:00
-- url     : https://prove2.me/theorems/3cadbbf1-b987-507e-a99d-0372c01f0fe7
-- title:
--   Aggregators between the exponential mean $M_{-6}$ and $A$ are general-minimax
-- statement:
--   **Aggregators between the exponential mean $M_{-6}$ and the arithmetic mean are general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Let
--   $$M_k(x_1,x_2)=\frac1k\log\frac{e^{kx_1}+e^{kx_2}}2\qquad(k\ne0)$$
--   be the exponential mean. Suppose $f$ is Borel measurable and, for all $x_1,x_2\in[0,1]$,
--   $$M_{-6}(x_1,x_2)\ \le\ f(x_1,x_2)\ \le\ \frac{x_1+x_2}2 .$$
--   Then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   This is the mirror image of the sandwich $A\le f\le M_6$ under the relabelling $x\mapsto1-x$, $f\mapsto1-f(1-\cdot,1-\cdot)$. The relabelling preserves $R_{\mathrm{Gen}}$ and maps $M_6$ to $M_{-6}$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_exp6neg_arith_sandwich (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      Real.log ((Real.exp (-6 * x₁) + Real.exp (-6 * x₂)) / 2) / (-6) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
