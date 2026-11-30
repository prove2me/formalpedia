-- Prove2me | Theorems.hex_27.hex_a7.Thm_GlobalTheory_T_right_translation_curve_sq_le_and_integral_deriv_eq_zero_alt
-- name    : GlobalTheory.T.right_translation_curve_sq_le_and_integral_deriv_eq_zero_alt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T20:56:23.851458+00:00
-- url     : https://prove2.me/theorems/27a7c116-d7d5-40bd-a06e-23a474f102b6
-- title:
--   T: right translation curve sq le and integral deriv eq zero alt
-- statement:
--   The T construction uses the right translation curve sq le and integral deriv eq zero alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RightTranslationCurveSqLeAndIntegralDerivEqZeroAStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RightTranslationCurveSqLeAndIntegralDerivEqZeroAStatement.lean#L6-L7

import Mathlib
import Definitions.hex_17.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RightTranslationCurveSqLeAndIntegralDerivEqZeroA
import Definitions.hex_c8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RightTranslationCurveSqLeAndIntegralDerivEqZeroAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.right_translation_curve_sq_le_and_integral_deriv_eq_zero_alt : ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [IsProbabilityMeasure μ] (c : ℝ → K), Continuous c → c 0 = 1 → ∀ f f' : K → ℂ, Continuous f → Continuous f' → (∀ x t, HasDerivAt (fun t : ℝ => f (x * c t)) (f' (x * c t)) t) → (∫ x, ‖f (x * c 1) - f x‖ ^ 2 ∂μ ≤ ∫ x, ‖f' x‖ ^ 2 ∂μ) ∧ ∫ x, f' x ∂μ = 0 := by sorry
