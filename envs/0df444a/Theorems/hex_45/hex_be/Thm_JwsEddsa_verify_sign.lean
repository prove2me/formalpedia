-- Prove2me | Theorems.hex_45.hex_be.Thm_JwsEddsa_verify_sign
-- name    : JwsEddsa.verify_sign
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:26:34.288868+00:00
-- url     : https://prove2.me/theorems/45be79b8-c845-55da-a0b4-31cd34a73ba4
-- title:
--   Honest EdDSA signatures pass cofactorless and cofactored verification
-- statement:
--   **Honest EdDSA signatures verify (abstract group).** Let $G$ be an additive abelian group with a codec (so $\mathrm{dec}(\mathrm{enc}\,P)=P$), $B\in G$ and $L\in\mathbb N$ with $0<L$ and $L\cdot B=0$. Let $s,r\in\mathbb N$ be arbitrary secret and nonce scalars and $H$ an arbitrary hash function from pairs of octet strings to naturals. Then the signature produced by honest signing, checked against the public key $\mathrm{enc}([s]B)$, passes the cofactorless verification, and also passes the cofactored verification for every cofactor $c$ (Ed448: $c=4$). Verification includes decoding $R$ and $A$ and the range check $S<L$.
--
--   **Limits.** Correctness for honestly generated signatures over an abstract group (RFC 8032 sections 3.3, 3.4, 5.2.6, 5.2.7; JOSE identifier Ed448: RFC 9864 section 2.2). It says nothing about Ed448 itself (curve, SHAKE256, key clamping), about decoding strictness, small-order points or malleability, about adversarial signatures, or about any implementation. For $B$ of infinite order the hypotheses $0<L$ and $L\cdot B=0$ cannot both hold, so the statement is silent there.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, sections 3.3, 3.4, 5.2.6, 5.2.7

import Mathlib
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

namespace JwsEddsa

/-- Honest EdDSA signatures verify (RFC 8032 sections 3.3, 3.4, 5.2.6, 5.2.7): for a
codec, a base point `B` with `L • B = 0` and `0 < L`, an arbitrary secret scalar `s`, nonce `r`
and hash function `H`, the signature `sign cd B L s r H` passes the cofactorless check and
the cofactored check for every cofactor `c`. -/
theorem verify_sign {G Oct : Type} [AddCommGroup G] (cd : Codec G Oct) (B : G) (L : ℕ)
    (hL : 0 < L) (hLB : L • B = 0) (s r : ℕ) (H : Oct → Oct → ℕ) :
    verifyCofactorless cd B L H (cd.enc (s • B)) (sign cd B L s r H) ∧
      ∀ c : ℕ, verifyCofactored cd B L c H (cd.enc (s • B)) (sign cd B L s r H) := by sorry

end JwsEddsa
