-- Prove2me | solution 1 for Formalism.L2.Pj.regularity_R1_extended_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:47:22.662036+00:00
-- url     : https://prove2.me/submissions/5a0f230b-f674-406a-b905-d92cefd1c059

import Definitions.hex_58.hex_cb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegralExtensionOfRegR1
import Definitions.hex_9c.hex_0c.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAtExtExtAll
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Theorems.hex_af.hex_f9.Thm_Formalism_L2_Pj_pt_realise
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_e1.hex_96.Thm_Formalism_L2_Pj_recPJ_vAt_inc
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
namespace Formalism.L2.Pj
theorem _root_.solution : RegularityR1 (recPJ h j hj) (extAll h j hj) := by
  intro w F hF la y'
  rw [extAll_vAt_inc]
  refine (h.reg j hj).int (dom_wtA w) (cutR_le T.C j w F.2) ?_ la y'.1 y'.2
  rintro la' _ ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := pt_realise h j hj la' y
  have := hF la' y'
  rw [recPJ_vAt_inc, hy'] at this
  exact this
end Formalism.L2.Pj
