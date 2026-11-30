-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.LatticeFinitenessFree.mtLoc_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:25:15.906219+00:00
-- url     : https://prove2.me/submissions/baf3d699-9efa-4c4c-8f23-9c588ff78395

import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
import Theorems.hex_51.hex_b8.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_isLocalized_of_span
import Theorems.hex_ee.hex_7a.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_mtSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Module
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {B : LocBase0 H what₂}
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.L2.Fam.NPC.LatticeFinitenessFree
theorem _root_.solution (hC : PartCompl B) : MtLoc B hC := fun i => isLocalized_of_span _ (span_mtSub hC i)
end Formalism.L2.Fam.NPC.LatticeFinitenessFree
