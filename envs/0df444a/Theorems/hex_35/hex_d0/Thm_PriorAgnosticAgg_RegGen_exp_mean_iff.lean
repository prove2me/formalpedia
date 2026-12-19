-- Prove2me | Theorems.hex_35.hex_d0.Thm_PriorAgnosticAgg_RegGen_exp_mean_iff
-- name    : PriorAgnosticAgg.RegGen_exp_mean_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:04:45.3121+00:00
-- url     : https://prove2.me/theorems/35d0ccea-71fc-558c-9668-a1f242d2c903
-- title:
--   $R_{\mathrm{Gen}}(M_k)=\tfrac14$ iff $|k|\le6$ for exponential means
-- statement:
--   **Exact minimax window for exponential means.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Let
--   $$M_k(x_1,x_2)=\frac1k\log\frac{e^{kx_1}+e^{kx_2}}2\qquad(k\ne0)$$
--   be the exponential (quasi-arithmetic) mean. For every real $k\ne0$,
--   $$R_{\mathrm{Gen}}(M_k)=\tfrac14\iff|k|\le6 .$$
--
--   So the exponential means form a one-parameter family whose minimax members are exactly $0<|k|\le 6$. Compare the analogous windows proved on the platform: power means are minimax exactly on a bounded interval, and Lehmer means exactly for $-\tfrac12\le p\le1$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_exp_mean_iff (k : ℝ) (hk0 : k ≠ 0) :
    RegGen.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k)
      = ((1 / 4 : ℝ) : EReal) ↔ |k| ≤ 6 := by sorry
end PriorAgnosticAgg
