-- Prove2me | solution 1 for Formalism.BasicNotions.ParamsT.four_dvd_nP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:25:53.031229+00:00
-- url     : https://prove2.me/submissions/8502a4df-ee0f-4ef5-9bbb-ba834e940b46

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField LevelStarExponents
namespace Formalism.BasicNotions
namespace ParamsT
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) : 4 ∣ T.nP := by
  rw [T.nP_eq]; exact ⟨2 * D.R.f * D.R.r + 1, by ring⟩
end ParamsT
end Formalism.BasicNotions
