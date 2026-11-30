-- Prove2me | solution 1 for Formalism.MainNotions.J.pSq_le_ptB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:53.676653+00:00
-- url     : https://prove2.me/submissions/a19bd0fb-659e-42c2-8ae8-056cb51d5434

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Theorems.hex_e6.hex_ea.Thm_Formalism_MainNotions_J_ptB_nonneg
import Theorems.hex_47.hex_eb.Thm_Formalism_BasicNotions_opNormAt_sq_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (u : D.what₂.Word) (h6 : Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u) (h : (D.fm u).PRat) (s : D.what₂.LL →+* ℂ) :
    Formalism.MainNotions.LocalQuadraticParts.pSq D u h s ≤ Formalism.MainNotions.product_first_zeroth_parts.ptB D u := by
  obtain ⟨_, _, _, ⟨h', _, hb⟩, _⟩ := h6
  exact opNormAt_sq_le _ _ _ _ ((D.fm u).lat_good D.R.m).1 (InfinitePlace.mk s)
    (IsTotallyComplex.isComplex _) ((D.fm u).PtL h) _ (ptB_nonneg D u) (hb (InfinitePlace.mk s))
end Formalism.MainNotions.J
