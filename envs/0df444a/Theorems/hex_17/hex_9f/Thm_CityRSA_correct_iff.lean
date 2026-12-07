-- Prove2me | Theorems.hex_17.hex_9f.Thm_CityRSA_correct_iff
-- name    : CityRSA.correct_iff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:51.881957+00:00
-- url     : https://prove2.me/theorems/179fc69b-33cf-5cae-9e31-e6ee32aceda2
-- title:
--   Textbook RSA correctness holds exactly when $ed\equiv 1 \pmod{\lambda(n)}$
-- statement:
--   Let $p\neq q$ be primes, $n=pq$, and $\lambda(n)=\operatorname{lcm}(p-1,q-1)$ the Carmichael function. For exponents $e,d\in\mathbb N$,
--   $$(m^e)^d = m \text{ for every } m\in\mathbb Z/n \iff ed\equiv 1 \pmod{\lambda(n)}.$$
--   So textbook RSA decryption inverts encryption on all of $\mathbb Z/n$ (not only on units) exactly under the Carmichael condition, which is weaker than $ed\equiv1\pmod{\varphi(n)}$.
-- source:
--   Rivest-Shamir-Adleman, CACM 1978, Section VI (correctness); Carmichael-function form standard

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **Textbook RSA correctness, exactly.** For distinct primes `p, q` and exponents `e, d`,
decryption inverts encryption on all of `ZMod (p * q)` if and only if
`e * d ≡ 1 (mod λ(p q))`, where `λ(p q) = lcm(p - 1, q - 1)`. -/
theorem correct_iff (p q e d : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∀ m : ZMod (p * q), rsaDec (p * q) d (rsaEnc (p * q) e m) = m) ↔
      e * d ≡ 1 [MOD carmichael p q] := by sorry

end CityRSA
