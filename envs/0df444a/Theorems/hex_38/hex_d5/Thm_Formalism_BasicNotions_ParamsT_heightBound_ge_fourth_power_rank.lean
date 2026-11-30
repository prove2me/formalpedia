-- Prove2me | Theorems.hex_38.hex_d5.Thm_Formalism_BasicNotions_ParamsT_heightBound_ge_fourth_power_rank
-- name    : Formalism.BasicNotions.ParamsT.heightBound_ge_fourth_power_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:19:48.240708+00:00
-- url     : https://prove2.me/theorems/38d5cefc-97c0-569b-9a14-0d0f6411e649
-- title:
--   Params T: height Bound ge fourth power rank
-- statement:
--   The Params T construction uses the height Bound ge fourth power rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L93-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L93-L99

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.ParamsT.heightBound_ge_fourth_power_rank {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    256 * (D.R.r : ℝ) ^ 4 ≤ LevelStarExponents.h0 L := by sorry
