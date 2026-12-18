-- Prove2me | solution 1 for GlobalTheory.T.lattice_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:43:57.115419+00:00
-- url     : https://prove2.me/submissions/b326e0a3-4634-458d-95cd-d56afc119386

import Mathlib
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStatementHolds
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_32.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStatementHoldsStatement
import Theorems.hex_9d.hex_42.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_MSt_latSt
import Theorems.hex_06.hex_64.Thm_GlobalTheory_FlatModel_LatDual_latSt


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
theorem _root_.solution : LatSt := by
  first | exact @GlobalTheory.FlatModel.LatDual.latSt | exact GlobalTheory.FlatModel.LatDual.latSt | (intros; apply GlobalTheory.FlatModel.LatDual.latSt <;> assumption)
end _root_.GlobalTheory.T
