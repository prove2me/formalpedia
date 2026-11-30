-- Prove2me | Theorems.hex_2a.hex_14.Thm_Formalism_BasicNotions_logdE_le_two_f_L
-- name    : Formalism.BasicNotions.logdE_le_two_f_L
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:30:46.105541+00:00
-- url     : https://prove2.me/theorems/2a14ce48-a7d5-5ab7-a698-b63d1dd1b3b4
-- title:
--   Basic Notions: logd E le two f L
-- statement:
--   The Basic Notions construction uses the logd E le two f L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L290-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L290-L293

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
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

theorem Formalism.BasicNotions.logdE_le_two_f_L {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) :
    logdE D ≤ 2 * (D.R.f : ℝ) * L.sc.L := by sorry
