-- Prove2me | Theorems.hex_2a.hex_8d.Thm_GlobalTheory_T_exists_surjective_pi_quotient_pow_ker_eq
-- name    : GlobalTheory.T.exists_surjective_pi_quotient_pow_ker_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:22:04.208734+00:00
-- url     : https://prove2.me/theorems/2a8d031f-6be6-4053-b0e7-5815374cf458
-- title:
--   T: exists surjective pi quotient pow ker eq
-- statement:
--   The T construction uses the exists surjective pi quotient pow ker eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSurjPiQuotPowKerEqStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSurjPiQuotPowKerEqStatement.lean#L6-L7

import Mathlib
import Definitions.hex_56.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjPiQuotPowKerEq
import Mathlib
import Definitions.hex_b6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjPiQuotPowKerEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_surjective_pi_quotient_pow_ker_eq : ∀ {A M : Type} [CommRing A] [IsDedekindDomain A] [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] (P : Ideal A), P.IsMaximal → ∀ (r d : ℕ), Module.finrank A M = d → ∃ g : M →ₗ[A] (Fin d → A ⧸ P ^ r), Function.Surjective g ∧ ∀ x, g x = 0 ↔ x ∈ (P ^ r) • (⊤ : Submodule A M) := by sorry
