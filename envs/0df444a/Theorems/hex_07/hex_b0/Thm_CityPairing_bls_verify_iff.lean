-- Prove2me | Theorems.hex_07.hex_b0.Thm_CityPairing_bls_verify_iff
-- name    : CityPairing.bls_verify_iff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:25.360771+00:00
-- url     : https://prove2.me/theorems/07b0aaa6-3483-5601-9ac8-2e44c1fa2386
-- title:
--   BLS signatures: correctness and uniqueness
-- statement:
--   Let $(P,e)$ be a bilinear group of prime order $p$ (additive notation). For all $x\in\mathbb Z/p$ and $h,\sigma\in G$: $\sigma$ verifies on the hash value $h$ under the public key $xP$, i.e. $e(\sigma,P)=e(h,xP)$, if and only if $\sigma=x\cdot h$. In particular honest signatures verify and signatures are unique.
-- source:
--   D. Boneh, B. Lynn, H. Shacham, Short Signatures from the Weil Pairing, ASIACRYPT 2001 / J. Cryptology 17(4), 2004, https://doi.org/10.1007/s00145-004-0314-9

import Mathlib
import Definitions.hex_e3.hex_e9.Def_CityPairing

namespace CityPairing

/-- **BLS: correctness and uniqueness of signatures (BLS04, the GDH signature scheme).** Under the public key
`x • P`, a signature `σ` on a message with hash value `h` verifies (`e(σ, P) = e(h, x • P)`)
if and only if `σ = x • h`. In particular honest signatures verify and signatures are unique. -/
theorem bls_verify_iff {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
    [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]
    (B : BilinGroup p G GT) (x : ZMod p) (h σ : G) :
    blsVerify B (x • B.P) h σ ↔ σ = x • h := by sorry

end CityPairing
