-- Prove2me | Theorems.hex_15.hex_db.Thm_GlobalTheory_T_twistedHeckeTestFunction_support_compact
-- name    : GlobalTheory.T.twistedHeckeTestFunction_support_compact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:36.452327+00:00
-- url     : https://prove2.me/theorems/15db95d2-bb5a-5f7a-abdb-e1199724529b
-- title:
--   T: twisted Hecke Test Function support compact
-- statement:
--   The T construction uses the twisted Hecke Test Function support compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHeckeTestFunctionSupportCompactStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHeckeTestFunctionSupportCompactStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHeckeTestFunctionSupportCompact
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_1c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHeckeTestFunctionSupportCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedHeckeTestFunction_support_compact : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (f : G.GAf → ℂ), IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f → ∃ Ω : Set G.GAf, IsCompact Ω ∧ ∀ g, f g ≠ 0 → g ∈ Ω := by sorry
