-- Prove2me | solution 1 for Formalism.MainNotions.BridgeUnipRad.emb_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:07.358091+00:00
-- url     : https://prove2.me/submissions/ddd13cd5-a95e-4a9c-9748-4820c7b406f2

import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeUnipRad
open MeasureTheory NumberField Matrix
open Formalism.MainNotions.S
variable (I : AutInst)
namespace Formalism.MainNotions.BridgeUnipRad
theorem _root_.solution (v : InfinitePlace I.F) (x : I.E) : I.φ v (star x) = starRingEnd ℂ (I.φ v x) := by
  obtain ⟨hcm, -, -, -⟩ := I.cm
  unfold Formalism.HermitianLatticesTheory.IsCMUnram at hcm
  exact hcm.2.1 (I.φ v) x
end Formalism.MainNotions.BridgeUnipRad
