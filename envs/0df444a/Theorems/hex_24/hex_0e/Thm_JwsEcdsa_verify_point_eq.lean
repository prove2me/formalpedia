-- Prove2me | Theorems.hex_24.hex_0e.Thm_JwsEcdsa_verify_point_eq
-- name    : JwsEcdsa.verify_point_eq
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:02:56.065601+00:00
-- url     : https://prove2.me/theorems/240ea242-dba4-54d3-a1ec-d0251946cd87
-- title:
--   ECDSA verification point equals the signing point
-- statement:
--   **The ECDSA verification point equals the signing point (abstract group).** Under the same hypotheses as the correctness theorem (finite additive abelian group $G$ of prime order $n$, nonzero $P\in G$, arbitrary $x_r:G\to\mathbb Z/n$, arbitrary $e\in\mathbb Z/n$, integers $1\le d<n$ and $1\le k<n$, and signing returning the pair $(r,s)$), the point recomputed by the verifier equals the point used by the signer:
--
--   $$(e\,s^{-1})\cdot P + (r\,s^{-1})\cdot (d\cdot P) \;=\; k\cdot P,$$
--
--   where the scalars $e s^{-1}$ and $r s^{-1}$ are taken as their representatives in $\{0,\dots,n-1\}$ and the inverse is that of the field $\mathbb Z/n$ ($s\ne0$ because signing returned a pair). This is the algebraic core of ECDSA verification: $u + v d \equiv (e + r d)s^{-1}\equiv k \pmod n$ and $n\cdot P=0$.
--
--   **Limits.** Abstract group only; nothing about P-384 parameters, hash functions, nonce generation, encodings, or deployed software. Source: FIPS 186-5 sections 6.4.1 and 6.4.2; RFC 6979 section 2.4.
-- source:
--   FIPS 186-5 sections 6.4.1 and 6.4.2 (https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf); RFC 6979 section 2.4 (https://www.rfc-editor.org/rfc/rfc6979.html#section-2.4)

import Mathlib
import Definitions.hex_91.hex_37.Def_JwsEcdsa

theorem JwsEcdsa.verify_point_eq (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ)
    (hn : Nat.Prime n) (hcard : Fintype.card G = n)
    (xr : G → ZMod n) (P : G) (hP : P ≠ 0) (e : ZMod n)
    (d : ℕ) (hd0 : 1 ≤ d) (hdn : d < n) (k : ℕ) (hk0 : 1 ≤ k) (hkn : k < n)
    (r s : ZMod n) (hsign : JwsEcdsa.sign xr P e d k = some (r, s)) :
    JwsEcdsa.verifyPoint P (JwsEcdsa.publicKey P d) e r s = k • P := by sorry
