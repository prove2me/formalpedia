-- Prove2me | Theorems.hex_2e.hex_d3.Thm_GlobalTheory_HeightCounting_nonempty_all_iff
-- name    : GlobalTheory.HeightCounting.nonempty_all_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:00.839988+00:00
-- url     : https://prove2.me/theorems/2ed3b2c1-da82-5b06-bbf1-8cf7af3ce4ed
-- title:
--   Height Counting: nonempty all iff
-- statement:
--   The Height Counting construction uses the nonempty all iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyAllIff.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonemptyAllIff.lean#L86-L87

import Mathlib
import Definitions.hex_67.hex_f5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_EMtLevel
import Definitions.hex_43.hex_41.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedRowLoc
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyAllIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.L2 Formalism.L2.NT
variable {D : D7} {C : NChoice D} {I : TwIn D}

theorem GlobalTheory.HeightCounting.nonempty_all_iff : Nonempty (NormalizedTwistCompatibility D C I) ↔ Nonempty (NAllC D C) ∧ GoodCl D C I := by sorry
