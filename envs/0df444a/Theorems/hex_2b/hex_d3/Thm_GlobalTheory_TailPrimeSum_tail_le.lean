-- Prove2me | Theorems.hex_2b.hex_d3.Thm_GlobalTheory_TailPrimeSum_tail_le
-- name    : GlobalTheory.TailPrimeSum.tail_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:53:42.34213+00:00
-- url     : https://prove2.me/theorems/2bd3ef8d-f748-550d-aea4-b2d471e3aaba
-- title:
--   Tail Prime Sum: tail le
-- statement:
--   The Tail Prime Sum construction uses the tail le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumLevelTailMulLogPrimesLe.lean#L45-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumLevelTailMulLogPrimesLe.lean#L45-L82

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumLevelTailMulLogPrimesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.TailPrimeSum

theorem GlobalTheory.TailPrimeSum.tail_le (N : ℕ) : ∀ (Q : Finset ℕ) (Y : ℝ), 0 < Y → (∀ p ∈ Q, p.Prime) →
    (∀ p ∈ Q, Y < p ∧ (p : ℝ) ≤ 2 ^ N * Y) →
    ∑ p ∈ Q, ((p : ℝ) ^ 3)⁻¹ * Real.log p ≤ 4 / Y ^ 2 := by sorry
