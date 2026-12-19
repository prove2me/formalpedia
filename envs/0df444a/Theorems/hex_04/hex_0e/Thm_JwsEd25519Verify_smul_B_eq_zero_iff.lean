-- Prove2me | Theorems.hex_04.hex_0e.Thm_JwsEd25519Verify_smul_B_eq_zero_iff
-- name    : JwsEd25519Verify.smul_B_eq_zero_iff
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:19:13.144953+00:00
-- url     : https://prove2.me/theorems/040e0e1a-6d9b-5f28-ab15-84382b9e5ee7
-- title:
--   Ed25519: the base point has order exactly L
-- statement:
--   For every $n$, $[n]B=(0,1)$ if and only if $L\mid n$; so the base point $B$ has order exactly $L$. Proof: $[L]B=(0,1)$ and $B\neq(0,1)$, $L$ is prime, so the order of $B$ in the group of curve points divides $L$ and is not $1$.
-- source:
--   RFC 8032 Table 1 (L is the order of B)

import Mathlib
import Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- [n]B = (0,1) exactly when L divides n: B has order L. -/
theorem smul_B_eq_zero_iff (n : ℕ) :
    smul n B = zero ↔ L ∣ n := by sorry

end JwsEd25519Verify
