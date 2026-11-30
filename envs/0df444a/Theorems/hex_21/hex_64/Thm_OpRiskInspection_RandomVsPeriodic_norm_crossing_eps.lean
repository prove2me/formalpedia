-- Prove2me | Theorems.hex_21.hex_64.Thm_OpRiskInspection_RandomVsPeriodic_norm_crossing_eps
-- name    : OpRiskInspection.RandomVsPeriodic.norm_crossing_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:27.615556+00:00
-- url     : https://prove2.me/theorems/216489ad-38c1-5916-93a1-13ed6c54ca22
-- title:
--   Single crossing of the normalized operating costs in the inspection interval
-- statement:
--   Let $\beta>1$. Notation: $\psi(z)=z$ for $z\le1$ and $\psi(z)=1+\log z$ for $z\ge1$; $h(\varepsilon)=1/(e^{\varepsilon}-1)$; $C_R(\varepsilon)=\psi(\beta\varepsilon/(1+\varepsilon))$, $C_D^0(\varepsilon)=\beta(1-\varepsilon/(e^{\varepsilon}-1))$, $C_D^A(\varepsilon)=1-\varepsilon/(e^{\varepsilon}-1)+\psi(\beta(1-e^{-\varepsilon})/2)$ and $C_D=\min(C_D^0,C_D^A)$ (definition `OpRiskInspection_RandomVsPeriodic_Normalized`).
--
--   Then the random policy's optimal operating cost is at most the periodic one for some interval length, and once this holds it holds strictly for every longer interval:
--
--   $$\exists\,\varepsilon>0:\ C_R(\varepsilon)\le C_D(\varepsilon),\qquad 0<\varepsilon_1<\varepsilon_2,\ C_R(\varepsilon_1)\le C_D(\varepsilon_1)\ \Longrightarrow\ C_R(\varepsilon_2)<C_D(\varepsilon_2).$$
--
--   So the set of normalized inspection intervals at which the periodic policy is strictly cheaper (before inspection costs) is an initial segment. This single-crossing property is the analytic core of the cost-threshold comparison in Proposition 4.
-- source:
--   Kim and Xu, Operational Risk Management: Optimal Inspection Policy, SSRN 3491006 (July 2023), Proposition 4 p. 17 and its proof pp. ec30-ec33; payoff branches (EC.2), (EC.4) pp. ec5-ec6

import Mathlib
import Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized

namespace OpRiskInspection.RandomVsPeriodic

/-- Single crossing in the inspection interval: once the random policy's optimal operating cost
is at most the periodic one at `ε₁`, it is strictly smaller at every longer interval `ε₂ > ε₁`;
and such an `ε` exists. -/
theorem norm_crossing_eps (β : ℝ) (hβ : 1 < β) :
    (∃ ε, 0 < ε ∧ costR β ε ≤ costD β ε) ∧
    ∀ ε₁ ε₂, 0 < ε₁ → ε₁ < ε₂ → costR β ε₁ ≤ costD β ε₁ → costR β ε₂ < costD β ε₂ := by sorry

end OpRiskInspection.RandomVsPeriodic
