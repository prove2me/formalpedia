-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.one_le_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:27:26.312498+00:00
-- url     : https://prove2.me/submissions/3eabef55-d7d5-47c3-a90a-0b6e3d7ca1ac

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (D : D7) : (1 : ℝ) ≤ (D.R.k : ℝ) := by
  have := D.R.m_add_three_le_k
  exact_mod_cast (by omega : 1 ≤ D.R.k)
end Formalism.MainNotions.AuxBlock8.Pf
