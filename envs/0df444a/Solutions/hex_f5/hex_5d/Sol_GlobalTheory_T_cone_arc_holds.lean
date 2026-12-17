-- Prove2me | solution 1 for GlobalTheory.T.cone_arc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:34:38.263184+00:00
-- url     : https://prove2.me/submissions/c006d453-6589-4260-aa93-2b25c6c2e34b

import Mathlib
import Definitions.hex_d8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeArcHolds
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_f4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeArcHoldsStatement
import Theorems.hex_c0.hex_92.Thm_GlobalTheory_ConeArc_coneArc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef GlobalTheory.ShFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ConeArcSt := by
  first | exact @GlobalTheory.ConeArc.coneArc | exact GlobalTheory.ConeArc.coneArc | (intros; apply GlobalTheory.ConeArc.coneArc <;> assumption)
end _root_.GlobalTheory.T
