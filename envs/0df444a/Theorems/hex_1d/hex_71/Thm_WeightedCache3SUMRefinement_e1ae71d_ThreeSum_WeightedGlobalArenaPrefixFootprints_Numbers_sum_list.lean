-- Prove2me | Theorems.hex_1d.hex_71.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaPrefixFootprints_Numbers_sum_list
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaPrefixFootprints.Numbers.sum_list
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T13:19:21.809635+00:00
-- url     : https://prove2.me/theorems/1d7113f8-2bc0-480f-a4a0-a3f99fde3680
-- title:
--   sum_list
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryArenaPrefixFootprints.lean#L214-L215
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryArenaPrefixFootprints.lean#L214-L215

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_ef.hex_07.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaPairMass
import Definitions.hex_62.hex_5a.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryDimensionsBudget
import Definitions.hex_38.hex_e1.Def_Submission_ThreeSum_LightTernaryInitialBudgets
import Definitions.hex_3e.hex_fa.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryMomentWeightBounds
import Definitions.hex_b4.hex_b3.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaCapacity
import Definitions.hex_71.hex_b6.Def_Submission_ThreeSum_LightTernaryPairedPotential
import Definitions.hex_1b.hex_af.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryMomentChannelResources
import Definitions.hex_32.hex_d4.Def_Submission_ThreeSum_LightTernaryAppendKeys
import Definitions.hex_ce.hex_1c.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaPrefixFootprints
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaPrefixFootprints
open WeightedGlobalArenaLayout WeightedGlobalArenaPairMass WeightedGlobalSignedPadding
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
attribute [local semireducible] Uniform

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaPrefixFootprints.Numbers.sum_list (A : Numbers) : A.list.sum=A.localSize+(A.radixCells+(A.joinCells+(A.hits+(A.sourceHistogram+(A.sourceWord+(A.prefixCells+(A.bankCells+(A.nearMetadata+(A.nearDivision+(A.frontendWord+(A.tensorCells+(A.tensorWord+(A.potentialWord+(A.spanCells+(A.originalMatrixCells+(A.menuCells+(A.budgets+(A.depth+(A.reporterWord+(A.reporterCells+(A.candidateScore+(A.prefixHeader+0)))))))))))))))))))))) := by sorry
