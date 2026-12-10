-- Prove2me | solution 1 for GlobalTheory.T.free_closed_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T15:18:47.764821+00:00
-- url     : https://prove2.me/submissions/762e8a95-730d-45e9-a8ec-ae6d2ece91e4

import Mathlib
import Definitions.hex_a9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeClosedHolds
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_fc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FreeClosedHoldsStatement
import Theorems.hex_fc.hex_10.Thm_GlobalTheory_TorRef_freeClosedSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FreeClosedSt := by
  first | exact @GlobalTheory.TorRef.freeClosedSt | exact GlobalTheory.TorRef.freeClosedSt | (intros; apply GlobalTheory.TorRef.freeClosedSt <;> assumption)
end _root_.GlobalTheory.T
