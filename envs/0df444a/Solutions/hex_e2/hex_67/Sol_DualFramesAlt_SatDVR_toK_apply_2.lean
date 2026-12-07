-- Prove2me | solution 2 for DualFramesAlt.SatDVR.toK_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:46.415372+00:00
-- url     : https://prove2.me/submissions/3d30ea1f-f04f-4179-8396-486ef4540a55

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
theorem solution (x : Fin r → O) (i : Fin r) : toK O K r x i = algebraMap O K (x i) := by 
  rfl
