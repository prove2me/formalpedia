-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.lw_c_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:59:56.854324+00:00
-- url     : https://prove2.me/submissions/77192501-9f09-42ce-9159-4c5793c1047b

import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Theorems.hex_3d.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_k_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hS : Formalism.MainNotions.SizesAt L) : Formalism.MainNotions.G.cG L ≤ 4 / 5 * L.sc.w'' D.R.n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDel, _⟩ := hS
  have h4 := hDel.2.2.2.1
  have hk := nd_k_ge (D := D)
  have h2 : 5 * L.Sc ≤ (D.R.k : ℝ) * L.Sc := mul_le_mul_of_nonneg_right hk L.Sc_pos.le
  unfold Formalism.MainNotions.G.cG
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
