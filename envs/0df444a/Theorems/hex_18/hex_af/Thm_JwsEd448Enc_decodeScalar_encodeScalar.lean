-- Prove2me | Theorems.hex_18.hex_af.Thm_JwsEd448Enc_decodeScalar_encodeScalar
-- name    : JwsEd448Enc.decodeScalar_encodeScalar
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:36:00.62152+00:00
-- url     : https://prove2.me/theorems/18af8a93-efe6-59c7-93ce-731dcfb857f9
-- title:
--   Ed448 scalar decoding inverts encoding below L
-- statement:
--   For every integer $S$ with $S<L$ ($L$ the Ed448 group order), `decodeScalar (encodeScalar S) = some S`. Source: RFC 8032 §5.2.6 step 6 and §5.2.7 step 1.
-- source:
--   RFC 8032 sections 5.2.6 step 6 and 5.2.7 step 1

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- Decoding the 57-octet encoding of a scalar below L returns it. -/
theorem decodeScalar_encodeScalar (S : ℕ) (h : S < L) :
    decodeScalar (encodeScalar S) = some S := by sorry

end JwsEd448Enc
