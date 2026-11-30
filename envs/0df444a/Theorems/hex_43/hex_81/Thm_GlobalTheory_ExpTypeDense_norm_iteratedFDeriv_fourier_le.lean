-- Prove2me | Theorems.hex_43.hex_81.Thm_GlobalTheory_ExpTypeDense_norm_iteratedFDeriv_fourier_le
-- name    : GlobalTheory.ExpTypeDense.norm_iteratedFDeriv_fourier_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:06.9028+00:00
-- url     : https://prove2.me/theorems/4381cfee-dcae-4a14-b7d5-df05ca04dd72
-- title:
--   Exp Type Dense: norm iterated FDeriv fourier le
-- statement:
--   The Exp Type Dense construction uses the norm iterated FDeriv fourier le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseAnalyticGrowthSchwartz.lean#L8-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseAnalyticGrowthSchwartz.lean#L8-L46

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

theorem GlobalTheory.ExpTypeDense.norm_iteratedFDeriv_fourier_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : 𝓢(E, ℂ)) {R : ℝ} (hR : 1 ≤ R) (hs : tsupport h ⊆ Metric.closedBall 0 R) (j : ℕ) (w : E) :
    ‖iteratedFDeriv ℝ j (𝓕 (h : E → ℂ)) w‖ ≤ (∫ v, ‖h v‖) * (4 * Real.pi * R) ^ j := by sorry
