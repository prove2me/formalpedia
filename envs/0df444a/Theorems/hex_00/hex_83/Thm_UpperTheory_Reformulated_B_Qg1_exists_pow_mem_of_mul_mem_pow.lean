-- Prove2me | Theorems.hex_00.hex_83.Thm_UpperTheory_Reformulated_B_Qg1_exists_pow_mem_of_mul_mem_pow
-- name    : UpperTheory.Reformulated.B.Qg1.exists_pow_mem_of_mul_mem_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:33.707228+00:00
-- url     : https://prove2.me/theorems/0083eceb-b19b-4b79-81ac-bc79bcfad907
-- title:
--   Qg1: exists pow mem of mul mem pow
-- statement:
--   The Qg1 construction uses the exists pow mem of mul mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsPowMemOfMulMemPow.lean#L3-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsPowMemOfMulMemPow.lean#L3-L20

import Mathlib
import Definitions.hex_d8.hex_ea.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPowMemOfMulMemPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qg1.exists_pow_mem_of_mul_mem_pow :
    ∀ {A : Type} [inst : CommRing A] [IsNoetherianRing A] (m : Ideal A) (δ : A),
    (∀ (a : A), δ * a = (0 : A) → a = (0 : A)) → ∀ (j : ℕ), ∃ (k : ℕ), j ≤ k ∧ ∀ (a : A), δ * a ∈ m ^ k → a ∈ m ^ j := by sorry
