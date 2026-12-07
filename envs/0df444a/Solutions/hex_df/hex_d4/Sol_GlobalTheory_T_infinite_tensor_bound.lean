-- Prove2me | solution 1 for GlobalTheory.T.infinite_tensor_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:34:31.371092+00:00
-- url     : https://prove2.me/submissions/4c0dd6f9-985c-485b-b254-5e13b7de56a8

import Mathlib
import Definitions.hex_08.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteTensorBound
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteTensorBoundStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_6d.hex_96.Thm_GlobalTheory_SumSize_infTensK_of_hypotheses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → InfTensK := by
  first | exact @GlobalTheory.SumSize.infTensK_of_hypotheses | exact GlobalTheory.SumSize.infTensK_of_hypotheses | (intros; apply GlobalTheory.SumSize.infTensK_of_hypotheses <;> assumption)
end _root_.GlobalTheory.T
