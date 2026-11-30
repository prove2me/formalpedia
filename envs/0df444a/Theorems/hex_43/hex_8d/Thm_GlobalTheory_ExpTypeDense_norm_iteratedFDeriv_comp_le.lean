-- Prove2me | Theorems.hex_43.hex_8d.Thm_GlobalTheory_ExpTypeDense_norm_iteratedFDeriv_comp_le
-- name    : GlobalTheory.ExpTypeDense.norm_iteratedFDeriv_comp_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:07.182953+00:00
-- url     : https://prove2.me/theorems/438d174f-5053-4d39-a3f4-668b0da6588a
-- title:
--   Exp Type Dense: norm iterated FDeriv comp le
-- statement:
--   The Exp Type Dense construction uses the norm iterated FDeriv comp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseAnalyticGrowthSchwartz.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseAnalyticGrowthSchwartz.lean#L48-L54

import Mathlib
import Definitions.hex_11.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
open scoped FourierTransform SchwartzMap
open MeasureTheory
open GlobalTheory GlobalTheory.ExpTypeDense

theorem GlobalTheory.ExpTypeDense.norm_iteratedFDeriv_comp_le {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : V →L[ℝ] E) {f : E → ℂ} {j : ℕ}
    (hf : ContDiff ℝ j f) (y : V) :
    ‖iteratedFDeriv ℝ j (f ∘ T) y‖ ≤ ‖iteratedFDeriv ℝ j f (T y)‖ * ‖T‖ ^ j := by sorry
