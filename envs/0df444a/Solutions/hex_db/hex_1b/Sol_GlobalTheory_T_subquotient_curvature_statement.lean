-- Prove2me | solution 1 for GlobalTheory.T.subquotient_curvature_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:26:39.336602+00:00
-- url     : https://prove2.me/submissions/5a37033c-4d9f-4ceb-ac94-5d10b30a0903

import Mathlib
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatementStatement
import Theorems.hex_58.hex_55.Thm_GlobalTheory_SubQuotCurv_subQuotCurvature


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms.SubQuotCurvature := by
  first | exact @GlobalTheory.SubQuotCurv.subQuotCurvature | exact GlobalTheory.SubQuotCurv.subQuotCurvature | (intros; apply GlobalTheory.SubQuotCurv.subQuotCurvature <;> assumption)
end _root_.GlobalTheory.T
