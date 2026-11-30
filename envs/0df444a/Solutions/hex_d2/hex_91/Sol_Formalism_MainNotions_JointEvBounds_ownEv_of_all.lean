-- Prove2me | solution 1 for Formalism.MainNotions.JointEvBounds.ownEv_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:39:18.357155+00:00
-- url     : https://prove2.me/submissions/6f8aca2b-a64e-4fb3-a8d2-68e195e7a4ed

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds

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
namespace JointEvBounds
theorem _root_.solution {P : ∀ x, Fm.Ix x → Prop} (h : ∀ x i, P x i) :
    S.OwnEv Fm fun _ _ x i => P x i :=
  ⟨0, fun x _ i => h x i⟩
end JointEvBounds
end Formalism.MainNotions
