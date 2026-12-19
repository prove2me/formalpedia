-- Prove2me | Theorems.hex_2c.hex_ca.Thm_IncentInfoAcq_cutoff_dominates
-- name    : IncentInfoAcq.cutoff_dominates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:28:01.321196+00:00
-- url     : https://prove2.me/theorems/2cca351e-550e-5a9d-843e-510be385064b
-- title:
--   Every positive induced precision is weakly improved by a cutoff
-- statement:
--   Suppose elasticity is increasing above one and the agent has a largest optimal precision for every admissible transfer. If $t$ induces positive precision, then
--   $$\exists d\ge0,\qquad \lambda(d)\ge\lambda(t).$$
--
--   This reduces optimization over all transfers to optimization over cutoff transfers.
-- source:
--   Fan Wu, Incentivizing Information Acquisition, https://arxiv.org/pdf/2410.13978v5, Appendix C, Step 1 pp. 45–48, equations (12)–(14).

import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
open IncentInfoAcq MeasureTheory Set Filter Topology

theorem IncentInfoAcq.cutoff_dominates (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1)
    (c : ℝ → ℝ) (hwp : WellPosed ϕ c) (t : ℝ → ℝ) (ht : IsAdmissible t)
    (hp : 0 < inducedPrecision ϕ c t) :
    ∃ d : ℝ, 0 ≤ d ∧ inducedPrecision ϕ c t ≤ inducedPrecision ϕ c (cutoff d) := by sorry
