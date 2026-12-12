-- Prove2me | solution 1 for MatroidHStarCore.ch_term_exponent_excess
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:37:32.740625+00:00
-- url     : https://prove2.me/submissions/9b816c18-9015-4d4c-8294-e19a733e8f6d

import Mathlib
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (k j : Nat) (hk : 2 ≤ k) :
    k * (j + 1) = (k - 1 + j) + (k - 1) * j + 1 ∧ (k - 1 + j) < k * (j + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor <;> nlinarith [Nat.zero_le (m*j)]
