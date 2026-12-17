-- Prove2me | solution 1 for GlobalTheory.T.comparison_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:42:54.069645+00:00
-- url     : https://prove2.me/submissions/b28c2fc5-2e2b-4b20-bcaf-aa21209dc75e

import Mathlib
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonStatementHolds
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_11.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonStatementHoldsStatement
import Theorems.hex_82.hex_44.Thm_GlobalTheory_FlatModel_cmpSt_holds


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
theorem _root_.solution : CmpSt := by
  first | exact @GlobalTheory.FlatModel.cmpSt_holds | exact GlobalTheory.FlatModel.cmpSt_holds | (intros; apply GlobalTheory.FlatModel.cmpSt_holds <;> assumption)
end _root_.GlobalTheory.T
