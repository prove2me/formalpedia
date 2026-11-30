-- Prove2me | Theorems.hex_3a.hex_e3.Thm_GlobalTheory_T_coeff_eq_zero_of_exp_decay_of_integral_identity
-- name    : GlobalTheory.T.coeff_eq_zero_of_exp_decay_of_integral_identity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:43.639987+00:00
-- url     : https://prove2.me/theorems/3ae39628-bef0-58d8-bfb9-39a4829770d8
-- title:
--   T: coeff eq zero of exp decay of integral identity
-- statement:
--   The T construction uses the coeff eq zero of exp decay of integral identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffEqZeroOfExpDecayOfIntegralIdentityStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffEqZeroOfExpDecayOfIntegralIdentityStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfExpDecayOfIntegralIdentity
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_d3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEqZeroOfExpDecayOfIntegralIdentityStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_eq_zero_of_exp_decay_of_integral_identity : ∀ (v : ℝ → ℂ) (K c : ℂ) (C α β : ℝ) (w : ℕ), 1 ≤ w → 0 < α → 0 < β → K ≠ 0 → (∀ y : ℝ, 0 < y → ‖v y‖ ≤ C * y ^ ((w : ℝ) / 2) * Real.exp (-α * y)) → (∀ a b : ℝ, 0 < a → a ≤ b → v b - v a = K * c * ∫ y in a..b, (y : ℂ) ^ w * (Real.exp (-β * y) : ℂ)) → c = 0 := by sorry
