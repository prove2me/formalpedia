-- Prove2me | Theorems.hex_32.hex_fc.Thm_Formalism_BasicNotions_log_rdE_le_scL
-- name    : Formalism.BasicNotions.log_rdE_le_scL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:02:41.127461+00:00
-- url     : https://prove2.me/theorems/32fc03de-579e-4b96-bcb2-1804ba19f727
-- title:
--   Basic Notions: log rd E le sc L
-- statement:
--   The Basic Notions construction uses the log rd E le sc L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L255-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/CoeNeZeroOfNotMem.lean#L255-L288

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem Formalism.BasicNotions.log_rdE_le_scL {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) : Real.log D.host.rdE ≤ L.sc.L := by sorry
