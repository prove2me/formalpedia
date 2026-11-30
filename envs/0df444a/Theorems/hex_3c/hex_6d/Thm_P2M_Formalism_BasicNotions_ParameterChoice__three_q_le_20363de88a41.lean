-- Prove2me | Theorems.hex_3c.hex_6d.Thm_P2M_Formalism_BasicNotions_ParameterChoice__three_q_le_20363de88a41
-- name    : P2M_Formalism_BasicNotions_ParameterChoice__three_q_le_20363de88a41
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:42.995073+00:00
-- url     : https://prove2.me/theorems/3c6dbfec-b2aa-45cb-bcae-4c2f7138b58e
-- title:
--   P2 M Formalism Basic Notions Parameter Choice  three q le 20363de88a41: P2 M Formalism Basic Notions Parameter Choice  three q le 20363de88a41
-- statement:
--   The P2 M Formalism Basic Notions Parameter Choice  three q le 20363de88a41 construction uses the P2 M Formalism Basic Notions Parameter Choice  three q le 20363de88a41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L66-L75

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

theorem P2M_Formalism_BasicNotions_ParameterChoice__three_q_le_20363de88a41 {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (j : ℕ) (hj : 1 ≤ j) :
    3 * (D.R.sigW j).2 + 1 ≤ D.R.r := by sorry

alias «Formalism».«BasicNotions».«ParameterChoice'».«three_q_le» := P2M_Formalism_BasicNotions_ParameterChoice__three_q_le_20363de88a41
