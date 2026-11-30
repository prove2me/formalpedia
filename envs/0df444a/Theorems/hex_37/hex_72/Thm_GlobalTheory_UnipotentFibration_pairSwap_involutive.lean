-- Prove2me | Theorems.hex_37.hex_72.Thm_GlobalTheory_UnipotentFibration_pairSwap_involutive
-- name    : GlobalTheory.UnipotentFibration.pairSwap_involutive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:22.320078+00:00
-- url     : https://prove2.me/theorems/3772d44e-5c79-47b6-8ad9-9ec4a126bbd4
-- title:
--   Unipotent Fibration: pair Swap involutive
-- statement:
--   The Unipotent Fibration construction uses the pair Swap involutive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfFibre.lean#L58-L58

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}

theorem GlobalTheory.UnipotentFibration.pairSwap_involutive : Function.Involutive (pairSwap (hnorm := hnorm)) := by sorry
