-- Prove2me | Theorems.hex_1b.hex_69.Thm_GlobalTheory_T_exists_spectral_valuation_algebraic_extension
-- name    : GlobalTheory.T.exists_spectral_valuation_algebraic_extension
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:00.263836+00:00
-- url     : https://prove2.me/theorems/1b693f9c-0d82-5371-8dc7-d40beb4057ce
-- title:
--   T: exists spectral valuation algebraic extension
-- statement:
--   The T construction uses the exists spectral valuation algebraic extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSpectralValuationAlgebraicExtensionStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSpectralValuationAlgebraicExtensionStatement.lean#L5-L6

import Mathlib
import Definitions.hex_59.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSpectralValuationAlgebraicExtension
import Definitions.hex_b4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSpectralValuationAlgebraicExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_spectral_valuation_algebraic_extension : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (f : AbsoluteValue K ℝ), IsNonarchimedean f → f.IsNontrivial → CompleteSpace (WithAbs f) → ∃ v : Valuation Ω ℝ≥0, (∀ x : K, (v (algebraMap K Ω x) : ℝ) = f x) ∧ ∀ x : Ω, v x ≤ 1 ↔ ∀ i, f ((minpoly K x).coeff i) ≤ 1 := by sorry
