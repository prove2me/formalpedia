-- Prove2me | Theorems.hex_30.hex_a8.Thm_JwsEd25519Enc_parity_of_negation
-- name    : JwsEd25519Enc.parity_of_negation
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:08:44.78769+00:00
-- url     : https://prove2.me/theorems/30a8d938-3da1-5c9f-b6df-7ee2ab29ff86
-- title:
--   Ed25519: x and p - x have opposite parity
-- statement:
--   For every integer $x$ with $0<x<p$ ($p=2^{255}-19$), $(p-x)\bmod 2\neq x\bmod 2$: the two square roots $x$ and $p-x$ of the same value have opposite parity, because $p$ is odd. Source: RFC 8032 §5.1.3 step 4 (select the root whose parity is $x_0$).
-- source:
--   RFC 8032 section 5.1.3 step 4

import Mathlib
import Definitions.hex_89.hex_20.Def_JwsEd25519Enc

namespace JwsEd25519Enc

/-- The roots x and p - x have different parity. -/
theorem parity_of_negation (x : ℕ) (h0 : 0 < x) (h1 : x < p) :
    (p - x) % 2 ≠ x % 2 := by sorry

end JwsEd25519Enc
