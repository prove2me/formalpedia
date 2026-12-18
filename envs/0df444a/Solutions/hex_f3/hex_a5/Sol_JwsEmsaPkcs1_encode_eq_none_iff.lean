-- Prove2me | solution 1 for JwsEmsaPkcs1.encode_eq_none_iff
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:08:09.031521+00:00
-- url     : https://prove2.me/submissions/48248bbf-c661-4697-b100-3cbb5f9d1c83

import Mathlib
import Definitions.hex_00.hex_9a.Def_JwsEmsaPkcs1

namespace JwsEmsaPkcs1

end JwsEmsaPkcs1

open JwsEmsaPkcs1

theorem solution (Hash : List UInt8 → List UInt8) (tooLong : List UInt8 → Bool)
    (pfx : List UInt8) (hLen : ℕ) (hH : ∀ M, (Hash M).length = hLen)
    (M : List UInt8) (emLen : ℕ) :
    encode Hash tooLong pfx M emLen = none ↔
      tooLong M = true ∨ emLen < pfx.length + hLen + 11 := by
  unfold encode encodeDigest
  by_cases h1 : tooLong M = true
  · simp [h1]
  · simp only [h1, if_false, Bool.false_eq_true, false_or]
    simp [List.length_append, hH]
