-- Prove2me | solution 1 for GlobalTheory.T.polarization_exists_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:52:59.853492+00:00
-- url     : https://prove2.me/submissions/64277d24-6c03-496b-8c81-fef86a85cd16

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationExistsOfComponents
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_6b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationExistsOfComponentsStatement
import Theorems.hex_9b.hex_49.Thm_GlobalTheory_TorRef_polExSt_of_steps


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
theorem _root_.solution : PolSuppSt → SiegLocSt → PolGlueSt → PhiDivZSt → PhiDivOSt → UniformSt → RefineSt → GenFanSt → GenMapSt → BlowExSt → BlowOrdSt → BlowPolSt → ConeArcSt → DomSt → PolExSt := by
  first | exact @GlobalTheory.TorRef.polExSt_of_steps | exact GlobalTheory.TorRef.polExSt_of_steps | (intros; apply GlobalTheory.TorRef.polExSt_of_steps <;> assumption)
end _root_.GlobalTheory.T
