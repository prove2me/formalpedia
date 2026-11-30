-- Prove2me | Theorems.hex_13.hex_ad.Thm_GlobalTheory_HeckeFamilyMatrices_strip_eval_decay
-- name    : GlobalTheory.HeckeFamilyMatrices.strip_eval_decay
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:52.856307+00:00
-- url     : https://prove2.me/theorems/13ad2e47-8954-5f89-bb8e-00041bebdbad
-- title:
--   Hecke Family Matrices: strip eval decay
-- statement:
--   The Hecke Family Matrices construction uses the strip eval decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripEvalPolynomialDecayMulImRpow.lean#L40-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StripEvalPolynomialDecayMulImRpow.lean#L40-L118

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_b5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StripEvalPolynomialDecayMulImRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
open Filter Topology

theorem GlobalTheory.HeckeFamilyMatrices.strip_eval_decay : ∀ (w n : ℕ) (a : ℂ) (V : ℍ → ℂ[X]) (C' c : ℝ), 1 ≤ w → 0 < c →
    (∀ τ, V τ ∈ degreeLT ℂ (w + 1)) →
    (∀ τ : ℍ, 1 ≤ τ.im → ∀ j ≤ w, ‖(V τ - C a).coeff j‖ ≤ C' * Real.exp (-c * τ.im) * (1 + ‖(τ : ℂ)‖) ^ w) →
    ∀ ε > 0, ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → 0 ≤ τ.re → τ.re ≤ n →
      ‖(V τ).eval (τ : ℂ)‖ * τ.im ^ (-(w : ℝ) / 2) < ε := by sorry
