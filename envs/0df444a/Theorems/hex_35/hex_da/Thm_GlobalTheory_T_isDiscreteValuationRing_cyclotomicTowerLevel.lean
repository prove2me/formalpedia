-- Prove2me | Theorems.hex_35.hex_da.Thm_GlobalTheory_T_isDiscreteValuationRing_cyclotomicTowerLevel
-- name    : GlobalTheory.T.isDiscreteValuationRing_cyclotomicTowerLevel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:39.543621+00:00
-- url     : https://prove2.me/theorems/35dab113-4e3a-52ba-a0b8-3041b68e4bd2
-- title:
--   T: is Discrete Valuation Ring cyclotomic Tower Level
-- statement:
--   The T construction uses the is Discrete Valuation Ring cyclotomic Tower Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevelStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevelStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isDiscreteValuationRing_cyclotomicTowerLevel : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 1 ≤ n → ∃ _ : IsDomain (On p n), IsDiscreteValuationRing (On p n) ∧ Irreducible (xn p n - 1) := by sorry
