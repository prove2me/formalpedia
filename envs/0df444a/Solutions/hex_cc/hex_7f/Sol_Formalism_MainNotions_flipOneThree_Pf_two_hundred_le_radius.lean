-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.two_hundred_le_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:21:50.429044+00:00
-- url     : https://prove2.me/submissions/15338d0e-7ad5-4e5f-a001-390ebfd5254a

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius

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
theorem _root_.solution {K : Cst} {CH : ℝ} {X : Dat} (B : Base K CH X) : (200 : ℝ) ≤ X.ar := by
  have := mul_le_mul B.hp25 B.hb8 (by norm_num) (by linarith [B.hp25])
  linarith [B.hpa]
end Formalism.MainNotions.flipOneThree.Pf
