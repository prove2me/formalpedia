-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.upNat_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:23:09.69006+00:00
-- url     : https://prove2.me/submissions/30240c81-10da-44ad-9448-a3efc0bb5f72

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_f9.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PUpNat
import Theorems.hex_ca.hex_ba.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_upn_isTr_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) : UpNat Tf := by
  intro i hi v c z hz
  obtain ⟨γ, η, κ, h1, h2, h3, h4, h5, h6⟩ := Tf.upN i hi v c z hz
  refine ⟨γ, η, κ, h1, h2, h3, h4, h5, fun h => ?_⟩
  funext s
  rw [h6 h s _ (upn_isTr_inv Tf i hi γ s), Units.val_inv_eq_inv_val]
  rfl
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
