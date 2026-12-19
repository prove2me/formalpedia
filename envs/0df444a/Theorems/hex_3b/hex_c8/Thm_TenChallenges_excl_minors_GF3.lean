-- Prove2me | Theorems.hex_3b.hex_c8.Thm_TenChallenges_excl_minors_GF3
-- name    : TenChallenges.excl_minors_GF3
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-18T14:17:48.959841+00:00
-- url     : https://prove2.me/theorems/3bc89495-7605-568d-8c9f-c6ac14a69196
-- title:
--   Ternary matroids: at most 4 excluded minors
-- statement:
--   Excluded minors for GF(3): U_{2,5}, U_{3,5}, F_7, F_7^* (Bixby, Seymour).
-- source:
--   child lemma of TenChallenges.challenge_02_r4_B7

import Definitions.hex_94.hex_0e.Def_TenChallenges_MatroidRepresentability

theorem TenChallenges.excl_minors_GF3 : ∀ [Fact (Nat.Prime 3)], ExcludedMinorsAtMost 3 1 4 := by sorry
