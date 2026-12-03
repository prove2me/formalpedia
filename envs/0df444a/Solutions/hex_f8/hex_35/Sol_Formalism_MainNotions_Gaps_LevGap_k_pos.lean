-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.k_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:46:36.887155+00:00
-- url     : https://prove2.me/submissions/41c32bf7-5162-4d36-ac24-09574721b7aa

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
open Formalism.MainNotions.Gaps.LG
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (R : Ranks) : 0 < R.k := by
  have := R.m_add_three_le_k
  omega
end Formalism.MainNotions.Gaps.LevGap
