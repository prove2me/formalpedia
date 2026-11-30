-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lowa_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:00.710137+00:00
-- url     : https://prove2.me/submissions/f2390fef-d06b-44b9-839f-91ee2111f428

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Theorems.hex_b6.hex_7d.Thm_Formalism_MainNotions_flipOneThree_Pf_b_le_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} {CH : ℝ} {X : Dat} (B : Base K CH X) : X.b' / 3 ≤ X.a := by
  have := b_le_a B
  linarith [B.hb8]
end Formalism.MainNotions.flipOneThree.Pf
