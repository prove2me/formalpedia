-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.PsiC_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:09:18.305543+00:00
-- url     : https://prove2.me/submissions/1c410d2e-7527-43ec-8d35-4bb807ff31ad

import Definitions.hex_51.hex_fe.Def_Formalism_LocalToGlobal_NumberFieldFamilies_GamCSpec
import Definitions.hex_dc.hex_e2.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdTie
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Module Module.End Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
namespace Formalism.L2.Fam.NPC
theorem _root_.solution (hC : PartCompl B) (hL : MtLoc B hC) (i : LocT B) : Function.Injective (PsiC B hC hL i) :=
  (Submodule.injective_subtype _).comp (mtEquiv B hC hL i).injective
end Formalism.L2.Fam.NPC
