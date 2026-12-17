-- Prove2me | solution 1 for GlobalTheory.T.lifting_of_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:07:18.950111+00:00
-- url     : https://prove2.me/submissions/ca340e9b-9e1a-4682-a5d2-e181b41579a5

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingOfComparison
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingOfComparisonStatement
import Theorems.hex_20.hex_cc.Thm_GlobalTheory_FlatModel_liftSt_of_cmpSt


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
theorem _root_.solution : CmpSt → LiftSt := by
  first | exact @GlobalTheory.FlatModel.liftSt_of_cmpSt | exact GlobalTheory.FlatModel.liftSt_of_cmpSt | (intros; apply GlobalTheory.FlatModel.liftSt_of_cmpSt <;> assumption)
end _root_.GlobalTheory.T
