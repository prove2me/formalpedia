-- Prove2me | solution 2 for GlobalTheory.Adopt.finite_infinite_psi_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:15.654479+00:00
-- url     : https://prove2.me/submissions/5c38eaae-8072-497f-8e0a-5707ba254717

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfConjMemOfPow
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Theorems.hex_0f.hex_48.Thm_TestFunctionNorms_GlobalTheory_CompanionTheory_TestVal_finPsi_infPsi
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
namespace _root_.GlobalTheory.Adopt
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → FinPsiK ∧ InfPsiK := by
  first | exact @TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.finPsi_infPsi | exact TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.finPsi_infPsi | (intros; apply TestFunctionNorms.GlobalTheory.CompanionTheory.TestVal.finPsi_infPsi <;> assumption)
end _root_.GlobalTheory.Adopt
