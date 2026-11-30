-- Prove2me | Theorems.hex_08.hex_a7.Thm_GlobalTheory_TraceCasimir_sum_mul_dualD
-- name    : GlobalTheory.TraceCasimir.sum_mul_dualD
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:49.826535+00:00
-- url     : https://prove2.me/theorems/08a72865-d49b-5042-9fd3-7421347ba447
-- title:
--   Trace Casimir: sum mul dual D
-- statement:
--   The Trace Casimir construction uses the sum mul dual D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L92-L101

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ A)
variable (hnd : ∀ x : A, (∀ y : A, LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0)
include hnd

theorem GlobalTheory.TraceCasimir.sum_mul_dualD : ∑ k, b k * dualD b k = ((gram b).det : A) := by sorry
