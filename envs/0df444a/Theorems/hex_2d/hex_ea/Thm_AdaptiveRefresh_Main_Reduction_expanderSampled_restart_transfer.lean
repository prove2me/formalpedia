-- Prove2me | Theorems.hex_2d.hex_ea.Thm_AdaptiveRefresh_Main_Reduction_expanderSampled_restart_transfer
-- name    : AdaptiveRefresh.Main.Reduction.expanderSampled_restart_transfer
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-12T23:55:09.476579+00:00
-- url     : https://prove2.me/theorems/2deaafcf-fb38-5566-8c1e-90f31cfc8438
-- title:
--   Joint success and restart scan guarantee for one sampled phase
-- statement:
--   For the unclipped sample branch, a measurable reference strategy provides the probability comparison for the joint event that the RAM produces successful outputs and the retiring sampler's scan recovers the live-edge table. The additional failure allowance is one half-failure budget.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_1b.hex_c6.Def_AdaptiveRefresh_Main_ExpanderCoordinatorInterface
set_option autoImplicit false
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

theorem AdaptiveRefresh.Main.Reduction.expanderSampled_restart_transfer (K n m T : ℕ) (c eta : ℝ) (G : Graph)
    (S : Strategy) (hK : 1 ≤ K) (pos : 0 < eta) (small : eta < 1 / 2)
    (valid : ValidGraph n G) (cap : G.length ≤ m) (unit : UnweightedInput G) (hS : Measurable S)
    (dense : n < G.length) (notExact : budgetSamplingRate K m eta (initialMaxDegree n G) ≠ 1) :
    ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
      (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
      continuousTapeLaw
        {ω | Successful (sampledRefreshProgram K) (sampledTransferBounds K c) n m 0 T eta G true S Q ω ∧
          ExpanderSamplerScans (sampledRefreshProgram K) n m T eta G S ω}ᶜ ≤
        continuousTapeLaw (budgetReferenceGood K n m T eta G S' Q)ᶜ +
          ENNReal.ofReal (budgetFailureHalf m c) := by sorry
