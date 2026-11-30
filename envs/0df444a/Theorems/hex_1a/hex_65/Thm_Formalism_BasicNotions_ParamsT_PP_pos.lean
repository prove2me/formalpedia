-- Prove2me | Theorems.hex_1a.hex_65.Thm_Formalism_BasicNotions_ParamsT_PP_pos
-- name    : Formalism.BasicNotions.ParamsT.PP_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:52:09.273383+00:00
-- url     : https://prove2.me/theorems/1a651dd6-3ff9-50d1-af74-1ca1b479568e
-- title:
--   Params T: PP pos
-- statement:
--   The Params T construction uses the PP pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L142-L144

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

theorem Formalism.BasicNotions.ParamsT.PP_pos {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P)
    (hZ : 0 < zBase L) : 0 < T.PP := by sorry
