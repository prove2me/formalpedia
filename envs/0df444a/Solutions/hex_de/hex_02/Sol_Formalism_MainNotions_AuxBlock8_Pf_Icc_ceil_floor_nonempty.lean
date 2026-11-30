-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.Icc_ceil_floor_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:35.898377+00:00
-- url     : https://prove2.me/submissions/6cc60c67-1064-4db3-a9a9-48bfa4cee0a7

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (y w : ℝ) (hw : 1 ≤ w) : (Finset.Icc ⌈y⌉ ⌊y + w⌋).Nonempty := by
  rw [Finset.nonempty_Icc, Int.le_floor]
  have := Int.ceil_lt_add_one y
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
