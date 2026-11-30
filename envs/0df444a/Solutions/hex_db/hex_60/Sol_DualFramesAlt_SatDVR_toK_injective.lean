-- Prove2me | solution 1 for DualFramesAlt.SatDVR.toK_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:55.148066+00:00
-- url     : https://prove2.me/submissions/c33acf89-434d-4794-bcf0-3e7ece7ffa32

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
theorem _root_.solution : Function.Injective (toK O K r) := by
  intro x y h
  funext i
  exact IsFractionRing.injective O K (congr_fun h i)
end DualFramesAlt.SatDVR
