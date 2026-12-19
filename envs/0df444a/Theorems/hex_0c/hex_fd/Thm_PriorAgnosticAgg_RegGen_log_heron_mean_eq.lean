-- Prove2me | Theorems.hex_0c.hex_fd.Thm_PriorAgnosticAgg_RegGen_log_heron_mean_eq
-- name    : PriorAgnosticAgg.RegGen_log_heron_mean_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:39:42.83852+00:00
-- url     : https://prove2.me/theorems/0cfd2024-f8ea-5c79-8b47-368140212255
-- title:
--   Logarithmic and Heronian means: $R_{\mathrm{Gen}}=1/4$
-- statement:
--   **The logarithmic and Heronian means are general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function over all binary-state information structures (Section 4.2 of the source), whose minimax value is $\tfrac14$ (Corollary 4.2). Consider two classical means of the reports $x_1,x_2\in[0,1]$:
--
--   1. the *logarithmic mean*
--   $$L(x_1,x_2)=\frac{x_1-x_2}{\ln x_1-\ln x_2}\quad(x_1\ne x_2,\ x_1,x_2>0),\qquad L(x,x)=x,$$
--   and $L=0$ when one report is $0$ and the other is not;
--   2. the *Heronian mean*
--   $$\mathrm{He}(x_1,x_2)=\frac{x_1+\sqrt{x_1x_2}+x_2}{3}.$$
--
--   Then
--   $$R_{\mathrm{Gen}}(L)=\tfrac14\qquad\text{and}\qquad R_{\mathrm{Gen}}(\mathrm{He})=\tfrac14 .$$
--
--   Both means therefore attain the general-structure minimax value, like the constant forecast $\tfrac12$. They join the power means $M_p$, $-2\le p\le4$, and the log-odds family $f_\alpha$, $\alpha\le1$, among the non-trivial minimax aggregators.
--
--   **Formalization Note.** The logarithmic mean is written inline as an `if`-expression with the stated boundary values.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; logarithmic mean: B. C. Carlson, The logarithmic mean, Amer. Math. Monthly 79 (1972) 615-618

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_log_heron_mean_eq :
    RegGen.{u} (fun x₁ x₂ => if x₁ = x₂ then x₁ else
        if 0 < x₁ ∧ 0 < x₂ then (x₁ - x₂) / (Real.log x₁ - Real.log x₂) else 0)
      = ((1 / 4 : ℝ) : EReal) ∧
    RegGen.{u} (fun x₁ x₂ => (x₁ + Real.sqrt (x₁ * x₂) + x₂) / 3) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
