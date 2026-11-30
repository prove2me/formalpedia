-- Prove2me | Theorems.hex_3b.hex_7d.Thm_GlobalTheory_T_isolate_maximal_among_primes_containing_etale
-- name    : GlobalTheory.T.isolate_maximal_among_primes_containing_etale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:30.736413+00:00
-- url     : https://prove2.me/theorems/3b7d56b0-4a88-46c7-a465-bcebf0b7c896
-- title:
--   T: isolate maximal among primes containing etale
-- statement:
--   The T construction uses the isolate maximal among primes containing etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolateMaximalAmongPrimesContainingEtaleStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsolateMaximalAmongPrimesContainingEtaleStatement.lean#L5-L6

import Mathlib
import Definitions.hex_cb.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolateMaximalAmongPrimesContainingEtale
import Mathlib
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsolateMaximalAmongPrimesContainingEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isolate_maximal_among_primes_containing_etale : ∀ (B D : Type) [CommRing B] [IsDedekindDomain B] [CommRing D] [Algebra B D] [Algebra.Etale B D] (f : B), f ≠ 0 → ∀ (Q : Ideal D), Q.IsMaximal → ∃ g : D, g ∉ Q ∧ ∀ Q' : Ideal D, Q'.IsPrime → algebraMap B D f ∈ Q' → g ∉ Q' → Q' = Q := by sorry
