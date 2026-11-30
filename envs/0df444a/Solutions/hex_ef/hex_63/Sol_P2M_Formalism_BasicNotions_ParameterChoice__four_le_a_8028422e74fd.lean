-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_ParameterChoice__four_le_a_8028422e74fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:32:04.730037+00:00
-- url     : https://prove2.me/submissions/310aa175-9f85-423f-9c2e-a0b9639c81c5

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Theorems.hex_08.hex_bb.Thm_P2M_Formalism_BasicNotions_ParameterChoice__k_le_a_1ea298772b84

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
theorem _root_.solution (P : ParameterChoice' D L) : 4 ≤ L.sc.a := by linarith [P.k_le_a, P.five_le_k]
end Formalism.BasicNotions.ParameterChoice'
