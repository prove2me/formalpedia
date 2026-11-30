-- Prove2me | Theorems.hex_25.hex_59.Thm_GlobalTheory_UnitaryTheta_integral_gaussian_unitary_pos
-- name    : GlobalTheory.UnitaryTheta.integral_gaussian_unitary_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:50.93571+00:00
-- url     : https://prove2.me/theorems/25598754-9748-5c4e-b5b1-e23a6fef73b5
-- title:
--   Unitary Theta: integral gaussian unitary pos
-- statement:
--   The Unitary Theta construction uses the integral gaussian unitary pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralGaussianUnitaryPos.lean#L8-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralGaussianUnitaryPos.lean#L8-L66

import Mathlib
import Definitions.hex_b6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaussianUnitary
import Definitions.hex_86.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaussianUnitaryPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.UnitaryTheta

theorem GlobalTheory.UnitaryTheta.integral_gaussian_unitary_pos : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (H : Sesq V), IsPosHerm H → ∀ a : V ≃ₗ[ℂ] V, (∀ z w, H (a z) (a w) = H z w) → LinearMap.det (1 - (a : V →ₗ[ℂ] V)) ≠ 0 → ∃ κ : ℝ, 0 < κ ∧ ∀ y v : V, Integrable (fun z => cexp (-(π : ℂ) * H (z - a z) z + π * H (y - a y) z + π * H z v)) μ ∧ ∫ z, cexp (-(π : ℂ) * H (z - a z) z + π * H (y - a y) z + π * H z v) ∂μ = κ / LinearMap.det (1 - (a : V →ₗ[ℂ] V)) * cexp (π * H y v) := by sorry
