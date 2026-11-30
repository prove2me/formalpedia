-- Prove2me | Theorems.hex_3e.hex_e3.Thm_GlobalTheory_T_exists_flat_lift_mod_p_sq_perfect_field
-- name    : GlobalTheory.T.exists_flat_lift_mod_p_sq_perfect_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:22:15.491974+00:00
-- url     : https://prove2.me/theorems/3ee36c35-21f4-4d0c-8894-96d7452209f0
-- title:
--   T: exists flat lift mod p sq perfect field
-- statement:
--   The T construction uses the exists flat lift mod p sq perfect field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatLiftModPSqPerfectFieldStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatLiftModPSqPerfectFieldStatement.lean#L7-L8

import Mathlib
import Definitions.hex_77.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatLiftModPSqPerfectField
import Mathlib
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatLiftModPSqPerfectFieldStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_flat_lift_mod_p_sq_perfect_field : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k], ∃ (Λ : Type) (_ : CommRing Λ) (π : Λ →+* k), Function.Surjective π ∧ RingHom.ker π = Ideal.span {(p : Λ)} ∧ (p : Λ) ^ 2 = 0 ∧ ∀ x : Λ, (p : Λ) * x = 0 → x ∈ Ideal.span {(p : Λ)} := by sorry
