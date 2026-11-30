-- Prove2me | Theorems.hex_1d.hex_d8.Thm_GlobalTheory_tsum_setIntegral_prod_eq_zero_of_inner
-- name    : GlobalTheory.tsum_setIntegral_prod_eq_zero_of_inner
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:08:48.470218+00:00
-- url     : https://prove2.me/theorems/1dd8913f-833e-4c26-898f-16d3ecd9d0d1
-- title:
--   Global Theory: tsum set Integral prod eq zero of inner
-- statement:
--   The Global Theory construction uses the tsum set Integral prod eq zero of inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumSetIntegralProdEqZeroOfInner.lean#L6-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumSetIntegralProdEqZeroOfInner.lean#L6-L50

import Mathlib
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumSetIntegralProdEqZeroOfInner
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

theorem GlobalTheory.tsum_setIntegral_prod_eq_zero_of_inner :
    ∀ {G X : Type} [MeasurableSpace G], Countable X → ∀ (ν : Measure G), SFinite ν → ∀ (𝓖 : Set G) (H : X → G × G → ℂ), (∀ x, AEStronglyMeasurable (H x) (ν.prod ν)) → ∫⁻ g₁ in 𝓖, ∫⁻ g₂ in 𝓖, ∑' x, ‖H x (g₁, g₂)‖ₑ ∂ν ∂ν ≠ ⊤ → (∀ g₂, ∑' x, ∫⁻ g₁ in 𝓖, ‖H x (g₁, g₂)‖ₑ ∂ν ≠ ⊤ → ∑' x, ∫ g₁ in 𝓖, H x (g₁, g₂) ∂ν = 0) → ∑' x, ∫ p in 𝓖 ×ˢ 𝓖, H x p ∂(ν.prod ν) = 0 := by sorry
