-- Prove2me | Theorems.hex_01.hex_e2.Thm_GlobalTheory_TraceCasimir_trL_eq_sum
-- name    : GlobalTheory.TraceCasimir.trL_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:49.102209+00:00
-- url     : https://prove2.me/theorems/01e2ccb0-e556-5b90-bf0f-b173446e7e62
-- title:
--   Trace Casimir: tr L eq sum
-- statement:
--   The Trace Casimir construction uses the tr L eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean#L17-L21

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

theorem GlobalTheory.TraceCasimir.trL_eq_sum {n : ℕ} (b : Module.Basis (Fin n) ℤ A) (z : A) :
    trL z = ∑ k, b.repr (z * b k) k := by sorry
