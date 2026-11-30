-- Prove2me | Theorems.hex_2a.hex_40.Thm_GlobalTheory_TupleCone_pow_mem_piece
-- name    : GlobalTheory.TupleCone.pow_mem_piece
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T13:02:43.765338+00:00
-- url     : https://prove2.me/theorems/2a40ad08-4b48-5548-a2e6-1f8f779d2112
-- title:
--   Tuple Cone: pow mem piece
-- statement:
--   The Tuple Cone construction uses the pow mem piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IsIntegralRatioRingIffMemAdjoin.lean#L123-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IsIntegralRatioRingIffMemAdjoin.lean#L123-L124

import Mathlib
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupleCone
open Polynomial
variable (o : Type*) [CommRing o] {L : Type*} [Field L] [Algebra o L] {σ : Type*} (t : σ → L)
variable {o t}

theorem GlobalTheory.TupleCone.pow_mem_piece (s : σ) (n : ℕ) : t s ^ n ∈ piece o t n := by sorry
