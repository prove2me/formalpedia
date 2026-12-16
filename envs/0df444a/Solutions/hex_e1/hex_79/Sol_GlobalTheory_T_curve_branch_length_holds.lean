-- Prove2me | solution 1 for GlobalTheory.T.curve_branch_length_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:20.190611+00:00
-- url     : https://prove2.me/submissions/0e1fb5a2-0daf-4d12-812b-00f9487b0e1e

import Mathlib
import Definitions.hex_aa.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CurveBranchLengthHolds
import Definitions.hex_f9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchProperAtPoint
import Definitions.hex_76.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchIntDecompose
import Definitions.hex_be.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranchInt
import Definitions.hex_19.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBranches
import Definitions.hex_a3.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StCurveBranchLength
import Definitions.hex_50.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StBranchNormalisation
import Definitions.hex_37.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegBallMass
import Definitions.hex_ea.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegLelongMono
import Definitions.hex_88.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSmallSetBallCover
import Definitions.hex_6c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CurveBranchLengthHoldsStatement
import Theorems.hex_55.hex_c1.Thm_GlobalTheory_CompanionTheory_Heights_CurveBranch_curveBranchLength


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GroundTheory.Heights₂.Heights.CurveBranchLength.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Heights.CurveBranch.curveBranchLength | exact GlobalTheory.CompanionTheory.Heights.CurveBranch.curveBranchLength | (intros; apply GlobalTheory.CompanionTheory.Heights.CurveBranch.curveBranchLength <;> assumption)
end _root_.GlobalTheory.T
