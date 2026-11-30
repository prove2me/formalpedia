-- Prove2me | Theorems.hex_1d.hex_1d.Thm_GlobalTheory_summable_norm_and_tsum_prod_fin
-- name    : GlobalTheory.summable_norm_and_tsum_prod_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:21.297027+00:00
-- url     : https://prove2.me/theorems/1d1dee8b-bdd5-4cf6-9fbf-999a39e46470
-- title:
--   Global Theory: summable norm and tsum prod fin
-- statement:
--   The Global Theory construction uses the summable norm and tsum prod fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricSeriesMultiIndex.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricSeriesMultiIndex.lean#L8-L25

import Mathlib
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section

theorem GlobalTheory.summable_norm_and_tsum_prod_fin (α : Type) (n : ℕ) (f : Fin n → α → ℂ)
    (hf : ∀ k, Summable fun a => ‖f k a‖) :
    (Summable fun m : Fin n → α => ‖∏ k, f k (m k)‖) ∧
      ∑' m : Fin n → α, ∏ k, f k (m k) = ∏ k, ∑' a, f k a := by sorry
