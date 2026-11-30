-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.ord_nsmul_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:40.628055+00:00
-- url     : https://prove2.me/submissions/14078a5f-01a2-43b7-a2da-ed59381a7718

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain
variable {φ : Formalism.HC.Frame}
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (h : φ.A) : φ.ord • h = 0 := by
  exact ord_nsmul_eq_zero h
end Formalism.MainNotions.Inhab
