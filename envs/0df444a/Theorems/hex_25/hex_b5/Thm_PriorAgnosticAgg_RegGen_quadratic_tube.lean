-- Prove2me | Theorems.hex_25.hex_b5.Thm_PriorAgnosticAgg_RegGen_quadratic_tube
-- name    : PriorAgnosticAgg.RegGen_quadratic_tube
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:26:19.093764+00:00
-- url     : https://prove2.me/theorems/25b546e4-b157-50a8-a23c-7cd6513f4f9f
-- title:
--   Aggregators with $|f-A|\le\tfrac25(x_1-x_2)^2$ are general-minimax
-- statement:
--   **Quadratic tube around the arithmetic mean.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). If $f$ is Borel measurable and, for all $x_1,x_2\in[0,1]$,
--   $$\Bigl|\,f(x_1,x_2)-\frac{x_1+x_2}2\,\Bigr|\ \le\ \frac25\,(x_1-x_2)^2,$$
--   then
--   $$R_{\mathrm{Gen}}(f)=\tfrac14 .$$
--
--   Unlike the one-sided sandwiches $A\le f\le U$, the aggregator may cross the arithmetic mean arbitrarily: neither symmetry nor any regularity beyond measurability is required. For instance, every exponential mean $\frac1k\log\frac{e^{kx_1}+e^{kx_2}}2$ with $|k|\le\tfrac{16}5$ lies in the tube, because $\log\cosh u\le u^2/2$.
--
--   A second-order expansion explains the constant. With a separable multiplier, upper and lower tube widths $\kappa,\kappa'$ can be certified only if $\kappa+\kappa'\le1$, so a symmetric tube needs $\kappa\le\tfrac12$. Independently, the anti-diagonal curvature test forbids $\kappa>\tfrac34$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_quadratic_tube (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (htube : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      |f x₁ x₂ - (x₁ + x₂) / 2| ≤ 2 / 5 * (x₁ - x₂) ^ 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
