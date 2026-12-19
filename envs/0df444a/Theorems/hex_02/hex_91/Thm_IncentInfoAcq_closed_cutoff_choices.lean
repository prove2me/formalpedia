-- Prove2me | Theorems.hex_02.hex_91.Thm_IncentInfoAcq_closed_cutoff_choices
-- name    : IncentInfoAcq.closed_cutoff_choices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:20:48.876969+00:00
-- url     : https://prove2.me/theorems/0291e694-8e52-549e-8176-a473187e23a0
-- title:
--   Closedness of the cutoffs admitting a participating best response
-- statement:
--   Suppose the cost of precision is lower semicontinuous and eventually bounded below by a constant greater than the unit budget. Let $K$ be a closed set of cutoff–precision pairs. Then the following subset of the real line is closed:
--   $$\{d\ge0:\exists\mu\in\arg\max_{\nu\ge0}[E(\nu;d)-c(\nu)],\ (d,\mu)\in K,\ E(\mu;d)\ge c(\mu)\}.$$
--
--   Taking all pairs yields the participating cutoffs. Imposing a lower bound on the product of cutoff and precision yields the closedness needed for the threshold minimum in Theorem 2.
-- source:
--   Fan Wu, Incentivizing Information Acquisition, https://arxiv.org/pdf/2410.13978v5, p. 12 footnote 18 and Appendix C p. 49, existence step for Theorem 2. Auxiliary closed-set formulation for the corrected cost hypothesis.

import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
open IncentInfoAcq MeasureTheory Set Filter Topology

theorem IncentInfoAcq.closed_cutoff_choices (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (c : ℝ → ℝ)
    (hc : LowerSemicontinuousOn c (Ici 0))
    (hlim : ∃ L : ℝ, 1 < L ∧ ∀ᶠ μ in atTop, L ≤ c μ)
    (K : Set (ℝ × ℝ)) (hK : IsClosed K) :
    IsClosed {d : ℝ | 0 ≤ d ∧ ∃ μ : ℝ, (d, μ) ∈ K ∧
      IsBestPrecision (fun ν => E ϕ ν (cutoff d)) c μ ∧ 0 ≤ E ϕ μ (cutoff d) - c μ} := by sorry
