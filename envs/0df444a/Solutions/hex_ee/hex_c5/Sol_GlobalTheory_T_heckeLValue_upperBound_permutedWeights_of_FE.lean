-- Prove2me | solution 1 for GlobalTheory.T.heckeLValue_upperBound_permutedWeights_of_FE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:04:42.285636+00:00
-- url     : https://prove2.me/submissions/a7713959-f083-4640-ad0f-56bc4bf8fe99

import Mathlib
import Definitions.hex_15.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLValueUpperBoundPermutedWeightsOfFE
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_b0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLValueUpperBoundPermutedWeightsOfFEStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_1e.hex_a6.Thm_GlobalTheory_SqTop_lBound_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.HeckeFunctionalEquationAbs → GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds.CompletedLBoundedInStrips → FieldDat → LBound := by
  first | exact @GlobalTheory.SqTop.lBound_of | exact GlobalTheory.SqTop.lBound_of | (intros; apply GlobalTheory.SqTop.lBound_of <;> assumption)
end _root_.GlobalTheory.T
