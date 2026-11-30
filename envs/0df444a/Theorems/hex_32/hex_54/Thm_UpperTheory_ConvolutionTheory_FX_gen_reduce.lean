-- Prove2me | Theorems.hex_32.hex_54.Thm_UpperTheory_ConvolutionTheory_FX_gen_reduce
-- name    : UpperTheory.ConvolutionTheory.FX.gen_reduce
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:26.439498+00:00
-- url     : https://prove2.me/theorems/3254c243-27a7-4167-874b-5409363275fb
-- title:
--   FX: gen reduce
-- statement:
--   The FX construction uses the gen reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/GenRed.lean#L149-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PolynomialCoefficientBounds/GenRed.lean#L149-L172

import Mathlib
import Definitions.hex_9f.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_MatrixEntryAbsSumUnitaryLieCoordinatesSplit
import Definitions.hex_39.hex_55.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_GenRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology

theorem UpperTheory.ConvolutionTheory.FX.gen_reduce :
    ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (n : ℕ), ∃ K : ℝ, 1 ≤ K ∧ ∀ α : τ × Fin n →₀ ℕ, ∃ G : (τ × Fin n → Fin n) → MvPolynomial (τ × Fin n) ℂ, (monomial α (1 : ℂ) = ∑ β, aeval (fun ti : τ × Fin n => rename (fun j => (ti.1, j)) (esymm (Fin n) ℂ (ti.2 + 1))) (G β) * ∏ u, X u ^ (β u : ℕ)) ∧ ∑ β, (∑ α ∈ (G β).support, ‖(G β).coeff α‖) ≤ K ^ α.degree := by sorry
