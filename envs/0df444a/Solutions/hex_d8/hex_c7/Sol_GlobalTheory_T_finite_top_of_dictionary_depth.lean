-- Prove2me | solution 1 for GlobalTheory.T.finite_top_of_dictionary_depth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T11:01:48.792022+00:00
-- url     : https://prove2.me/submissions/9c7703dc-3a1e-406a-b941-79f698b3f4ab

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTopOfDictionaryDepth
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTopOfDictionaryDepthStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_61.hex_0d.Thm_GlobalTheory_SumSize_TopInt_finTopK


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → FinTopK := by
  first | exact @GlobalTheory.SumSize.TopInt.finTopK | exact GlobalTheory.SumSize.TopInt.finTopK | (intros; apply GlobalTheory.SumSize.TopInt.finTopK <;> assumption)
end _root_.GlobalTheory.T
