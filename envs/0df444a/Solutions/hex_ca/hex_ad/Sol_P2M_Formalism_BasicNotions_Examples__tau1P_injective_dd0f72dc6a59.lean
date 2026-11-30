-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__tau1P_injective_dd0f72dc6a59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:34:07.853808+00:00
-- url     : https://prove2.me/submissions/9992b92f-b052-4ac5-b1f1-7d3a4ba63cb5

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_f4.hex_75.Thm_Formalism_HC_Frame_tau1_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (φ : Formalism.HC.Frame) : Function.Injective (tau1P φ) := fun _ _ h =>
  φ.tau1_injective (congrArg Subtype.val h)
end Formalism.BasicNotions.Examples₂
