-- Prove2me | Theorems.hex_08.hex_bb.Thm_P2M_Formalism_BasicNotions_ParameterChoice__k_le_a_1ea298772b84
-- name    : P2M_Formalism_BasicNotions_ParameterChoice__k_le_a_1ea298772b84
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:42:13.273055+00:00
-- url     : https://prove2.me/theorems/08bb89ef-199f-4fbe-be0b-4c1b231b17cd
-- title:
--   P2 M Formalism Basic Notions Parameter Choice  k le a 1ea298772b84: P2 M Formalism Basic Notions Parameter Choice  k le a 1ea298772b84
-- statement:
--   The P2 M Formalism Basic Notions Parameter Choice  k le a 1ea298772b84 construction uses the P2 M Formalism Basic Notions Parameter Choice  k le a 1ea298772b84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L77-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L77-L81

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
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

theorem P2M_Formalism_BasicNotions_ParameterChoice__k_le_a_1ea298772b84 (P : ParameterChoice' D L) : (D.R.k : ℝ) ≤ L.sc.a := by sorry

alias «Formalism».«BasicNotions».«ParameterChoice'».«k_le_a» := P2M_Formalism_BasicNotions_ParameterChoice__k_le_a_1ea298772b84
