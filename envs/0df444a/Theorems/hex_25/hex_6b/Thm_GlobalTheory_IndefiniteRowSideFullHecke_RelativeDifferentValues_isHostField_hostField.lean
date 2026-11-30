-- Prove2me | Theorems.hex_25.hex_6b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_isHostField_hostField
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.isHostField_hostField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:01:34.429861+00:00
-- url     : https://prove2.me/theorems/256b8e6f-c622-594f-85be-ff2e372b80a2
-- title:
--   Relative Different Values: is Host Field host Field
-- statement:
--   The Relative Different Values construction uses the is Host Field host Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L107-L108

import Mathlib
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues

theorem GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.isHostField_hostField (e q₁ d : ℕ) : IsHostField (hostField e q₁ d) e q₁ d := by sorry
