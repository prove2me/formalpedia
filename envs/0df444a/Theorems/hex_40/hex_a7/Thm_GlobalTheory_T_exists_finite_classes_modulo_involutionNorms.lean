-- Prove2me | Theorems.hex_40.hex_a7.Thm_GlobalTheory_T_exists_finite_classes_modulo_involutionNorms
-- name    : GlobalTheory.T.exists_finite_classes_modulo_involutionNorms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:15.047077+00:00
-- url     : https://prove2.me/theorems/40a76b73-64b9-5708-8252-bbd49c963f94
-- title:
--   T: exists finite classes modulo involution Norms
-- statement:
--   The T construction uses the exists finite classes modulo involution Norms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteClassesModuloInvolutionNormsStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteClassesModuloInvolutionNormsStatement.lean#L6-L11

import Mathlib
import Definitions.hex_7f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteClassesModuloInvolutionNorms
import Mathlib
import Definitions.hex_50.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteClassesModuloInvolutionNormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_classes_modulo_involutionNorms : ∀ (K : Type) [Field K] [NumberField K] (τ : K ≃+* K), (∀ x, τ (τ x) = x) → ∀ S : Finset ℕ,
    ∃ M : Finset K, ∀ a : K, a ≠ 0 → τ a = a →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ∃ (b x y : K), b ≠ 0 ∧ a = x * (b * τ b) ∧ b * τ b = y * a ∧
      ∃ d : ℕ, ¬ ℓ ∣ d ∧ IsIntegral ℤ ((d : K) * x) ∧ IsIntegral ℤ ((d : K) * y)) →
    ∃ m ∈ M, ∃ e : K, e ≠ 0 ∧ a = e * m * τ e := by sorry
