-- Prove2me | Theorems.hex_24.hex_0f.Thm_JwsEd25519Enc_parseSig_rejects_large_S
-- name    : JwsEd25519Enc.parseSig_rejects_large_S
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:14:12.917758+00:00
-- url     : https://prove2.me/theorems/240f1e1d-d234-5f31-b435-5587880997f4
-- title:
--   Ed25519 signature parsing rejects S at least L
-- statement:
--   For all $x,y,S$ with $y<p$ and $L\le S<2^{256}$, parsing the 64 octets of `sigBytes x y S` fails. So a valid signature cannot be changed to an accepted one by adding $L$ to the scalar half (when the sum is below $2^{256}$). Source: RFC 8032 §5.1.7 step 1.
-- source:
--   RFC 8032 section 5.1.7 step 1

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- A signature whose scalar half is at least L is rejected at parsing, whatever the point half. -/
theorem parseSig_rejects_large_S (x y S : ℕ) (hy : y < p) (h1 : L ≤ S) (h2 : S < 2 ^ 256) :
    parseSig (sigBytes x y S) = none := by sorry

end JwsEd25519Enc
