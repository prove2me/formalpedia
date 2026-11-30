-- Prove2me | Theorems.hex_41.hex_f5.Thm_GlobalTheory_gauss_weighted_iteratedFDeriv_bounded
-- name    : GlobalTheory.gauss_weighted_iteratedFDeriv_bounded
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:27:09.974739+00:00
-- url     : https://prove2.me/theorems/41f5246b-d7a7-4ac3-be11-7db29cbcf5bf
-- title:
--   Global Theory: gauss weighted iterated FDeriv bounded
-- statement:
--   The Global Theory construction uses the gauss weighted iterated FDeriv bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianQuadraticFormSchwartzBounds.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianQuadraticFormSchwartzBounds.lean#L8-L50

import Mathlib
import Definitions.hex_61.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivTruncExpICompLe
import Definitions.hex_79.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianQuadraticFormSchwartzBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
noncomputable section
open GlobalTheory

theorem GlobalTheory.gauss_weighted_iteratedFDeriv_bounded : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (c : ℝ), 0 < c → (∀ x, c * ‖x‖ ^ 2 ≤ (Q x x).re) →
    ∀ (b k : ℕ) (B : ℝ), ∃ C : ℝ, ∀ x : V,
      ‖x‖ ^ k * Real.exp (B * ‖x‖) * ‖iteratedFDeriv ℝ b (fun y => Complex.exp (-(Q y y))) x‖ ≤ C := by sorry
