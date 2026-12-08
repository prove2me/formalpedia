-- Prove2me | Theorems.hex_12.hex_64.Thm_CityKEX_hint_necessary
-- name    : CityKEX.hint_necessary
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:38:11.044991+00:00
-- url     : https://prove2.me/theorems/1264f2f7-fbe0-5b22-b7ab-667f632f410d
-- title:
--   Without a hint, noise-tolerant key derivation is constant
-- statement:
--   Let $q\ge1$ and $f,g:\mathbb{Z}_q\to\{0,1\}$. If $f(v)=g(w)$ for all $v,w\in\mathbb{Z}_q$ with $|v-w|\le1$ (absolute value of the representative in $(-q/2,q/2]$), then $f$ is constant: $f(v)=f(v^\prime)$ for all $v,v^\prime$. So two parties holding values that differ by at most $1$ cannot derive a common non-constant bit without communication.
-- source:
--   Folklore remark, not taken from a cited paper; it motivates the signal of J. Ding, X. Xie, X. Lin, A simple provably secure key exchange scheme based on the learning with errors problem, 2012, https://eprint.iacr.org/2012/688 and the reconciliation hint of C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070

import Mathlib
import Definitions.hex_dc.hex_53.Def_CityKEX

namespace CityKEX

open Matrix

/-- A hint is necessary (folklore remark, not from a cited paper): if two key-derivation functions
`f, g : ℤ_q → {0,1}` agree (`f v = g w`) whenever `|v - w| ≤ 1`, then `f` is constant. -/
theorem hint_necessary {q : ℕ} [NeZero q] (f g : ZMod q → Bool)
    (h : ∀ v w : ZMod q, absZ (v - w) ≤ 1 → f v = g w) (v v' : ZMod q) : f v = f v' := by sorry

end CityKEX
