-- Prove2me | Theorems.hex_19.hex_7b.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedFrontendResources_bank_controls
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedFrontendResources.bank_controls
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T11:19:29.437426+00:00
-- url     : https://prove2.me/theorems/197b492e-6bf3-4da6-841f-d208c93ee457
-- title:
--   bank_controls
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/FrontendResources.lean#L83-L93
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/FrontendResources.lean#L83-L93

import Definitions.hex_14.hex_79.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_CountFrontend
import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_e1.hex_3e.Def_Submission_ThreeSum_TernaryRadixOverhead
import Definitions.hex_c7.hex_8b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_FrontendResources
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedFrontendResources
open Light ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.LightWeightedNearPair ThreeSum.LightWeightedQueryPlan
open ThreeSum.WeightedBankStageModel ThreeSum.LightWeightedPreparedWanted
open Filter StageBounds ThreeSum.TernaryCodeSemantics
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedFrontendResources.bank_controls (N nb groups count R A : ℕ) :
    nb+2^(2*N+1)+16≤word N nb groups count R A ∧
    2*N+3≤word N nb groups count R A ∧
    (N+1)*nb≤word N nb groups count R A ∧
    N*nb≤word N nb groups count R A ∧
    4*(4^N*A)+3≤word N nb groups count R A ∧
    LightWeightedBankAssembly.valueBound N A≤word N nb groups count R A ∧
    4*(4^N*LightWeightedBankAssembly.valueBound N A)+3≤word N nb groups count R A := by sorry
