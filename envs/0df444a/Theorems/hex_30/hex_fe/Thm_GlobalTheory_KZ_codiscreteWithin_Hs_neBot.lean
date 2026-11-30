-- Prove2me | Theorems.hex_30.hex_fe.Thm_GlobalTheory_KZ_codiscreteWithin_Hs_neBot
-- name    : GlobalTheory.KZ.codiscreteWithin_Hs_neBot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:27:06.467838+00:00
-- url     : https://prove2.me/theorems/30feeea2-1567-4fef-b78a-0bc6739a7fd4
-- title:
--   KZ: codiscrete Within Hs ne Bot
-- statement:
--   The KZ construction uses the codiscrete Within Hs ne Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerNeZero.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelUnitInTowerNeZero.lean#L11-L25

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionNeZero
import Definitions.hex_43.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.codiscreteWithin_Hs_neBot : (Filter.codiscreteWithin Hs).NeBot := by sorry
