-- Prove2me | Theorems.hex_1f.hex_14.Thm_JwsEd25519Curve_encode_decode
-- name    : JwsEd25519Curve.encode_decode
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T07:24:00.743275+00:00
-- url     : https://prove2.me/theorems/1f145065-6a68-5ae1-8148-83d2bcbde4bd
-- title:
--   Ed25519: point decoding accepts only canonical encodings of curve points
-- statement:
--   If the decoder of §5.1.3 returns a point $P$ from an octet string $s$, then $P$ is on the curve and `encode P = s`. So every accepted string is the canonical encoding of the decoded point: non-canonical $y\ge p$, wrong lengths, and values with no square root are all rejected. Combined with `decode_encode`, decoding is a bijection between the canonical encodings of curve points and the curve points.
-- source:
--   RFC 8032 section 5.1.3 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.1.3)

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

namespace JwsEd25519Curve

open JwsEd25519Enc

/-- Whatever the decoder accepts is a curve point and the input is its canonical encoding. -/
theorem encode_decode (s : List Byte) (P : Fp × Fp) (h : decodePoint s = some P) :
    OnCurve P ∧ encode P = s := by sorry

end JwsEd25519Curve
