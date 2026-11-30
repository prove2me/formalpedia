-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.LatticeFinitenessFree.span_latJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:02.181594+00:00
-- url     : https://prove2.me/submissions/1721f43d-690e-48a3-a122-3277c28ef370

import Definitions.hex_8e.hex_d4.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IsLocalizedOfSpan
import Definitions.hex_a8.hex_17.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeStd0Of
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
open NumberField IsDedekindDomain Formalism.BasicNotions Module Polynomial
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.LatticeFinitenessFree
open Formalism.L2.Fam.NPC
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (B : LocBase0 H what₂)
variable {B}
namespace Formalism.L2.Fam.NPC.LatticeFinitenessFree
theorem _root_.solution (j : ℕ) (w : what₂.places.Pl) : Submodule.span what₂.LL (latJ j w) = ⊤ := by
  have hb := what₂.jMt_basis (what₂.muTw w) j (Module.Free.chooseBasis what₂.LL _)
  refine span_top_of_image what₂.embLL (what₂.jMt (what₂.muTw w) j) _ hb.1 hb.2 _ ?_
  have h := (what₂.MtLat (what₂.muTw w) j).span_top
  refine le_antisymm le_top (h ▸ Submodule.span_mono fun v hv => ?_)
  obtain ⟨x, rfl⟩ := what₂.MtLat_sub _ _ v hv
  exact ⟨x, hv, rfl⟩
end Formalism.L2.Fam.NPC.LatticeFinitenessFree
