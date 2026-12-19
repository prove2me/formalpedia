-- Prove2me | Theorems.hex_48.hex_85.Thm_PriorAgnosticAgg_RegGen_power_mean_neg_iff
-- name    : PriorAgnosticAgg.RegGen_power_mean_neg_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:51:23.922064+00:00
-- url     : https://prove2.me/theorems/48850345-78ab-5a2c-a53c-e2aba63489a3
-- title:
--   Negative power means: $R_{\mathrm{Gen}}(M_p)=1/4$ iff $p\ge-2$
-- statement:
--   **Exact general-minimax range of the negative power means.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For $p<0$ let
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p}\quad(x_1,x_2>0),\qquad M_p=0\ \text{ if a report is }0,$$
--   which is the continuous extension. Then
--   $$R_{\mathrm{Gen}}(M_p)=\tfrac14\iff p\ge-2 .$$
--
--   Together with the positive case ($R_{\mathrm{Gen}}(M_p)=\tfrac14\iff p\le4$ for $p>0$), the power means that attain the general minimax value are exactly those with exponent in $[-2,4]$. The geometric mean ($p=0$) is also minimax.
--
--   **Formalization Note** Lean's real power gives $0^p=0$ for $p\ne0$, so the printed formula would not be the continuous extension at a zero report. The statement therefore uses an explicit `if` with value $0$ there.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_neg_iff (p : ℝ) (hp : p < 0) :
    RegGen.{u} (fun x₁ x₂ => if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      = ((1 / 4 : ℝ) : EReal) ↔ -2 ≤ p := by sorry
end PriorAgnosticAgg
