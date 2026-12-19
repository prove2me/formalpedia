-- Prove2me | Theorems.hex_1d.hex_e1.Thm_JwsEd448Enc_encodeScalar_top_bits
-- name    : JwsEd448Enc.encodeScalar_top_bits
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:36:53.370525+00:00
-- url     : https://prove2.me/theorems/1de1b28b-3a16-5b11-bcf4-470ce9dddfe3
-- title:
--   Ed448 scalar encoding: the ten top bits are zero
-- statement:
--   For every $S<L$: the 57th octet of `encodeScalar S` is $0$, and the 56th octet (index $55$) exists and is below $64$, so the ten most significant bits of the 57-octet string are zero. Source: RFC 8032 §5.2.6 step 6 ("the ten most significant bits of the final octets are always zero").
-- source:
--   RFC 8032 section 5.2.6 step 6

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- For S below L the final octet of the scalar encoding is zero and the preceding octet is below 64. -/
theorem encodeScalar_top_bits (S : ℕ) (h : S < L) :
    (encodeScalar S).getLast? = some 0 ∧
    ∃ b, (encodeScalar S)[55]? = some b ∧ b.val < 64 := by sorry

end JwsEd448Enc
