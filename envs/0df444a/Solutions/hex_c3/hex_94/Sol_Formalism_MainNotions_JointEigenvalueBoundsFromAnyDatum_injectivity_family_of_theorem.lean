-- Prove2me | solution 1 for Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.injectivity_family_of_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:14:08.748329+00:00
-- url     : https://prove2.me/submissions/5484282a-1909-4ae5-8b5e-9eb17bebf7a5

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Theorems.hex_53.hex_ea.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_fourth_hypothesis_of_lifting
import Theorems.hex_d2.hex_91.Thm_Formalism_MainNotions_JointEvBounds_ownEv_of_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
namespace JointEigenvalueBoundsFromAnyDatum
theorem _root_.solution (h : ThinScalesBound.OrbitValuationBound Fm) : JointEigenvalueBoundsFromAnyDatum.admF4 Fm :=
  let ⟨C, h⟩ := h; ⟨C, JointEvBounds.ownEv_of_all Fm fun x i => JointEigenvalueBoundsFromAnyDatum.fourth_hypothesis_of_lifting _ C (h x i)⟩
end JointEigenvalueBoundsFromAnyDatum
end Formalism.MainNotions
