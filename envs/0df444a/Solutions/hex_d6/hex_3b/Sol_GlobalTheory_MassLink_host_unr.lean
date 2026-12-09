-- Prove2me | solution 1 for GlobalTheory.MassLink.host_unr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:40:43.488216+00:00
-- url     : https://prove2.me/submissions/2df061d0-2934-430c-b2d5-ac24ba74298c

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_86.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedClassOfCmHost
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_ca.hex_99.Thm_Formalism_L2_Pj_unramBridge_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
open GlobalTheory GlobalTheory.MassLink
namespace GlobalTheory.MassLink
theorem _root_.solution : ∀ D : D7, letI : IsCMField D.host.E := D.host.isCMField_hostE;
    GlobalTheory.UCls.Unr D.host.E := fun D =>
  letI : IsCMField D.host.E := D.host.isCMField_hostE
  Formalism.L2.Pj.unramBridge_holds D.host.E (Formalism.L2.Pj.cmUnram_conj D)
end GlobalTheory.MassLink
