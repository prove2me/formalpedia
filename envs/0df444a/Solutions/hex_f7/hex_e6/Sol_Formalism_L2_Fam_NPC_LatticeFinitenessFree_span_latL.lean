-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_latL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:08.060139+00:00
-- url     : https://prove2.me/submissions/244f79d8-34b9-4c85-9414-12d352980cec

import Definitions.hex_9e.hex_1b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_JMtInjective
import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
import Theorems.hex_a6.hex_32.Thm_Formalism_L2_Fam_NPC_LatticeFinitenessFree_span_top_of_image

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
namespace Formalism.L2.Fam.NPC.LatticeFinitenessFree
theorem _root_.solution (i : LocT B) : Submodule.span what₂.LL (latL B i) = ⊤ := by
  have hb := what₂.jMt_basis (what₂.muTw (wOf B i)) (jOf B i) (Module.Free.chooseBasis what₂.LL _)
  refine span_top_of_image what₂.embLL (what₂.jMt (what₂.muTw (wOf B i)) (jOf B i)) _ hb.1 hb.2 _ ?_
  have h := (what₂.MtLat (what₂.muTw (wOf B i)) (jOf B i)).span_top
  refine le_antisymm le_top (h ▸ Submodule.span_mono fun v hv => ?_)
  obtain ⟨x, rfl⟩ := what₂.MtLat_sub _ _ v hv
  exact ⟨x, hv, rfl⟩
end Formalism.L2.Fam.NPC.LatticeFinitenessFree
