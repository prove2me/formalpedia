-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.div_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:11:42.278577+00:00
-- url     : https://prove2.me/submissions/06634de2-b3ff-4bf4-9443-f6c73d1d67f7

import Definitions.hex_fd.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensAbs
import Definitions.hex_17.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdDensityFacts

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (x w Yb c : ℝ) (hw : 0 < w) (hYb : 400 ≤ Yb) (h : x * Yb ≤ c * w) : x / w ≤ c / Yb := by
  rw [div_le_div_iff₀ hw (by linarith)]
  linarith
end Formalism.MainNotions.flipOneThree.Pf
