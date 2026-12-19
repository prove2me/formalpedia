-- Prove2me | Theorems.hex_09.hex_dc.Thm_PriorAgnosticAgg_RegCI_avg_eq
-- name    : PriorAgnosticAgg.RegCI_avg_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:50:06.381723+00:00
-- url     : https://prove2.me/theorems/09dc338e-cd10-51d9-aa51-90fa44df3930
-- title:
--   Simple averaging: $R_{\mathrm{CI}}=R^{\{0,1\}}_{\mathrm{CI}}=1/16$ (Tables 2 and 4)
-- statement:
--   **The worst-case regret of simple averaging is exactly $\tfrac1{16}$.** Let $f_{\mathrm{SA}}(x_1,x_2)=\tfrac{x_1+x_2}2$ be the simple average of the two experts' forecasts. Let $R_{\mathrm{CI}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ against the omniscient Bayesian forecast. The worst case ranges over all state spaces $\Theta=\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all conditionally independent information structures (Section 2). Let $R^{\{0,1\}}_{\mathrm{CI}}(f)$ be the same quantity with the state space fixed to $\{0,1\}$. Then
--   $$R_{\mathrm{CI}}(f_{\mathrm{SA}})=R^{\{0,1\}}_{\mathrm{CI}}(f_{\mathrm{SA}})=\frac1{16}=0.0625 .$$
--
--   This proves the "Simple Averaging" rows of Table 2 (unknown state space) and Table 4 (known state space $\{0,1\}$) of the paper. Both settings have the same value, so knowing the state space does not help simple averaging. The worst case is one perfectly informed expert and one uninformed expert under a uniform prior. The averaged forecast is then always off by $\tfrac14$.
--
--   **Formalization Note** `RegCI f` and `Reg f P` are the platform's worst-case regrets over conditionally independent instances (respectively those with $\theta_1=0$, $\theta_2=1$), valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Table 2 (unknown state space) and Table 4 (known state space {0,1}): Simple Averaging, worst-case regret 0.0625

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_avg_eq :
    RegCI.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) = ((1 / 16 : ℝ) : EReal) ∧
    Reg.{u} (fun x₁ x₂ => (x₁ + x₂) / 2) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 16 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
