-- Prove2me | Theorems.hex_0c.hex_e5.Thm_JwsEd448Enc_encodePoint_length
-- name    : JwsEd448Enc.encodePoint_length
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-18T19:22:29.32807+00:00
-- url     : https://prove2.me/theorems/0ce5a487-9a32-5eda-9493-508a429aaa6f
-- title:
--   Ed448 point encoding length
-- statement:
--   Ed448 public keys and the point R of a signature are 57 octets: for all natural numbers $x,y$, `encodePoint x y` has length $57$ (no hypothesis on $x,y$ is needed since the coding keeps $y + 2^{455}(x \bmod 2)$ modulo $2^{456}$). Source: RFC 8032 §5.2.2 and Table 2 ($b=456$).
-- source:
--   RFC 8032 section 5.2.2 (https://www.rfc-editor.org/rfc/rfc8032.html#section-5.2.2)

import Mathlib
import Definitions.hex_67.hex_aa.Def_JwsEd448Enc

namespace JwsEd448Enc

/-- An encoded Ed448 point (and so a public key) has 57 octets. -/
theorem encodePoint_length (x y : ℕ) :
    (encodePoint x y).length = 57 := by sorry

end JwsEd448Enc
