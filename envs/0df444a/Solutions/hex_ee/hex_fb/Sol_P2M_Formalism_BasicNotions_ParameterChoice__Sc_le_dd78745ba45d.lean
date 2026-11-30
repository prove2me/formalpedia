-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__Sc_le_dd78745ba45d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:19:30.82613+00:00
-- url     : https://prove2.me/submissions/367795f5-f0f3-49f8-b763-bc9d28040883

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_af.hex_77.Thm_P2M_Formalism_BasicNotions_ParameterChoice__kSc_le_a_e2f254362643

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.ParameterChoice'
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.BasicNotions.ParameterChoice'
theorem _root_.solution (P : ParameterChoice' D L) : 5 * L.Sc ≤ L.sc.a := by
  have := P.kSc_le_a
  nlinarith [P.five_le_k, L.Sc_pos]
end Formalism.BasicNotions.ParameterChoice'
