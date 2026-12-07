-- Prove2me | solution 2 for Formalism.MainNotions.Inhab.card_nsmul_zmod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:49.917556+00:00
-- url     : https://prove2.me/submissions/90884e3b-f3fc-4b14-8fa8-69d540a1cb77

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
variable {N : ℕ} [NeZero N]
theorem solution (h : ZMod N) : N • h = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
