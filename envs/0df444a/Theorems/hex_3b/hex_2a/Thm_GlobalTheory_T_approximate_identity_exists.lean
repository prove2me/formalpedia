-- Prove2me | Theorems.hex_3b.hex_2a.Thm_GlobalTheory_T_approximate_identity_exists
-- name    : GlobalTheory.T.approximate_identity_exists
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:17:03.973555+00:00
-- url     : https://prove2.me/theorems/3b2aeb70-b2cd-5e9c-afe6-d022e9a4f62a
-- title:
--   T: approximate identity exists
-- statement:
--   The T construction uses the approximate identity exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApproximateIdentityExistsStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ApproximateIdentityExistsStatement.lean#L11-L12

import Mathlib
import Definitions.hex_7f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityExists
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_a6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.approximate_identity_exists : ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure], ∃ φ : ℕ → Mat n → ℝ, (∀ k, IsTest (φ k)) ∧ (∀ k y, 0 ≤ φ k y) ∧ (∀ k, ∫ y : G n, φ k y.val ∂μ = 1) ∧ ∀ N ∈ 𝓝 (1 : G n), ∀ᶠ k in atTop, ∀ y : G n, φ k y.val ≠ 0 → y ∈ N := by sorry
