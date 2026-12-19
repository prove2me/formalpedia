-- Prove2me | Theorems.hex_13.hex_e2.Thm_IncentInfoAcq_symmetric_payoff
-- name    : IncentInfoAcq.symmetric_payoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:18:59.656867+00:00
-- url     : https://prove2.me/theorems/13e2923a-7381-5ac5-9654-9c853fb7e650
-- title:
--   Symmetric truthful payoffs supporting a prescribed precision
-- statement:
--   Let $t$ be an admissible transfer, $\varphi$ a signal density and $l>0$ a reference precision. There exists an admissible even transfer $u$ whose truthful payoff satisfies
--   $$\widehat E(\mu;u)\le E(\mu;t)\quad(\mu\ge 0),\qquad \widehat E(l;u)=E(l;t).$$
--
--   Hence deviations in precision under mandatory truthful reporting are no more profitable relative to the reference precision than in the original problem.
-- source:
--   Fan Wu, Incentivizing Information Acquisition, https://arxiv.org/pdf/2410.13978v5, Appendix C, pp. 45–46, equations (12)–(13) and the symmetrization immediately following them.

import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
open IncentInfoAcq MeasureTheory Set Filter Topology

theorem IncentInfoAcq.symmetric_payoff (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (t : ℝ → ℝ)
    (ht : IsAdmissible t) (l : ℝ) (hl : 0 < l) :
    ∃ u : ℝ → ℝ, IsAdmissible u ∧ (∀ x, u (-x) = u x) ∧
      (∀ μ, 0 ≤ μ → Ehat ϕ μ u ≤ E ϕ μ t) ∧ Ehat ϕ l u = E ϕ l t := by sorry
