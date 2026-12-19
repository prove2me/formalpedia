-- Prove2me | Theorems.hex_45.hex_e1.Thm_JwsEd25519Enc_splitPoint_encodePoint
-- name    : JwsEd25519Enc.splitPoint_encodePoint
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:07:19.830484+00:00
-- url     : https://prove2.me/theorems/45e18170-c531-55e7-8f52-b561d15e2db6
-- title:
--   Ed25519 point decoding step 1 inverts encoding
-- statement:
--   For all $x,y\in\mathbb N$ with $y<p$, `splitPoint (encodePoint x y) = some (y, x mod 2)`: reading the 32 octets as a little-endian integer, bit 255 is $x \bmod 2$ and clearing it gives $y$, which is below $p$ so decoding does not fail. No bound on $x$ is assumed (only $x \bmod 2$ is used). Source: RFC 8032 §5.1.2 and §5.1.3 step 1.
-- source:
--   RFC 8032 sections 5.1.2 and 5.1.3 step 1

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- Decoding step 1 inverts the point encoding when y < p. -/
theorem splitPoint_encodePoint (x y : ℕ) (hy : y < p) :
    splitPoint (encodePoint x y) = some (y, x % 2) := by sorry

end JwsEd25519Enc
