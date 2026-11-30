-- Prove2me | solution 1 for DualFramesAlt.SatDVR.toK_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:31.242723+00:00
-- url     : https://prove2.me/submissions/a2536f3a-00e3-417f-8886-a71eaf3ce54f

import Mathlib
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.SatDVR
variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
namespace DualFramesAlt.SatDVR
theorem _root_.solution (x : Fin r → O) (i : Fin r) : toK O K r x i = algebraMap O K (x i) := rfl
end DualFramesAlt.SatDVR
