-- Prove2me | Theorems.hex_44.hex_0d.Thm_Formalism_BasicNotions_ParamsT_nodeGap_ge_fourth_power_rank
-- name    : Formalism.BasicNotions.ParamsT.nodeGap_ge_fourth_power_rank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:34:57.771273+00:00
-- url     : https://prove2.me/theorems/440d5320-ea26-59c0-8140-707191d2c217
-- title:
--   Params T: node Gap ge fourth power rank
-- statement:
--   The Params T construction uses the node Gap ge fourth power rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L101-L103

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

theorem Formalism.BasicNotions.ParamsT.nodeGap_ge_fourth_power_rank {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    D.NodeGap (256 * (D.R.r : ℝ) ^ 4) := by sorry
