-- Prove2me | Theorems.hex_0c.hex_68.Thm_GlobalTheory_T_exists_trace_ne_zero_finite_local_zmod_prime_pow
-- name    : GlobalTheory.T.exists_trace_ne_zero_finite_local_zmod_prime_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:22:09.489268+00:00
-- url     : https://prove2.me/theorems/0c68a5cb-5003-4302-8712-53c4ae7e26e3
-- title:
--   T: exists trace ne zero finite local zmod prime pow
-- statement:
--   The T construction uses the exists trace ne zero finite local zmod prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNeZeroFiniteLocalZmodPrimePowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTraceNeZeroFiniteLocalZmodPrimePowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNeZeroFiniteLocalZmodPrimePow
import Mathlib
import Definitions.hex_96.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTraceNeZeroFiniteLocalZmodPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_trace_ne_zero_finite_local_zmod_prime_pow : ∀ (l b e : ℕ) [Fact l.Prime] (B : Type) [CommRing B] [Finite B] [Algebra (ZMod (l ^ b)) B] (π : B), 0 < e → (∀ x : B, ¬ IsUnit x ↔ π ∣ x) → Ideal.span {((l : ℕ) : B)} = Ideal.span {π ^ e} → Nat.card B = Nat.card (B ⧸ Ideal.span {π}) ^ (b * e) → ¬ l ^ b ∣ e → ∃ c : B, Algebra.trace (ZMod (l ^ b)) B c ≠ 0 := by sorry
