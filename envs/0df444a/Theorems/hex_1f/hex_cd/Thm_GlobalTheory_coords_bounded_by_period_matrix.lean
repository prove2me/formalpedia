-- Prove2me | Theorems.hex_1f.hex_cd.Thm_GlobalTheory_coords_bounded_by_period_matrix
-- name    : GlobalTheory.coords_bounded_by_period_matrix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:49.025437+00:00
-- url     : https://prove2.me/theorems/1fcdc719-1b40-4ada-bbf1-d0bc1b89fe1e
-- title:
--   Global Theory: coords bounded by period matrix
-- statement:
--   The Global Theory construction uses the coords bounded by period matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientBoundPeriodBasis.lean#L5-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientBoundPeriodBasis.lean#L5-L58

import Mathlib
import Definitions.hex_7e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientBoundPeriodBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.coords_bounded_by_period_matrix : ∀ (g r : ℕ) (lam : Fin r → Fin g → ℂ) (ρ : Fin g → Fin r → ℂ) (E F : Fin g → Fin g → ℂ) (τ : Fin g → Fin g → ℂ) (P Q : Fin r → Fin g → ℝ), (∀ m, lam m = ∑ k, (P m k : ℂ) • E k + ∑ k, (Q m k : ℂ) • F k) → (∀ j, F j = ∑ i, τ i j • E i) → (∀ i, ∑ m, ρ i m • lam m = Pi.single i 1) → ∀ u : Fin g → ℂ, ∃ a : Fin g → ℂ, u = ∑ k, a k • E k ∧ ‖a‖ ≤ (g : ℝ) * ((r : ℝ) * ‖ρ‖ * (‖P‖ + (g : ℝ) * ‖Q‖ * ‖τ‖)) * ‖u‖ := by sorry
