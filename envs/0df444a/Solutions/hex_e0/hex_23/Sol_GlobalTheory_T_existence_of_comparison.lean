-- Prove2me | solution 1 for GlobalTheory.T.existence_of_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:43:05.552351+00:00
-- url     : https://prove2.me/submissions/0181e8e1-034e-4d1c-8af5-9371eab33271

import Mathlib
import Definitions.hex_d5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistenceOfComparison
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_c5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistenceOfComparisonStatement
import Theorems.hex_c6.hex_42.Thm_GlobalTheory_FlatModel_exSt_of_cmpSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : CmpSt → ExSt := by
  first | exact @GlobalTheory.FlatModel.exSt_of_cmpSt | exact GlobalTheory.FlatModel.exSt_of_cmpSt | (intros; apply GlobalTheory.FlatModel.exSt_of_cmpSt <;> assumption)
end _root_.GlobalTheory.T
