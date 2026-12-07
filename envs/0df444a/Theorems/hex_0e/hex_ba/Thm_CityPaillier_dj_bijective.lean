-- Prove2me | Theorems.hex_0e.hex_ba.Thm_CityPaillier_dj_bijective
-- name    : CityPaillier.dj_bijective
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:03.328277+00:00
-- url     : https://prove2.me/theorems/0eba4698-c718-5d4a-aaef-177d87d5ee90
-- title:
--   Damgård–Jurik: $\mathbb Z_{n^s}\times\mathbb Z_n^*\cong\mathbb Z_{n^{s+1}}^*$ via $(m,r)\mapsto(1+n)^m r^{n^s}$
-- statement:
--   Throughout, $n = pq$ for distinct primes $p, q$ with $\gcd(n,(p-1)(q-1)) = 1$, $\lambda = \operatorname{lcm}(p-1,q-1)$ and $L(u) = \lfloor (u-1)/n\rfloor$. For every $s \ge 0$, the map
--
--   $$\mathcal E_s(m, r) = (1+n)^m\, r^{n^s} \bmod n^{s+1}, \qquad m \in \mathbb Z/n^s,\ r \in (\mathbb Z/n)^*,$$
--
--   takes values in the units of $\mathbb Z/n^{s+1}$, is a bijection $\mathbb Z/n^s \times (\mathbb Z/n)^* \to (\mathbb Z/n^{s+1})^*$, and is a group homomorphism: $\mathcal E_s(m_1+m_2, r_1r_2) = \mathcal E_s(m_1,r_1)\mathcal E_s(m_2,r_2)$.
--
--   This is the structure theorem behind the Damgård–Jurik generalisation of Paillier's cryptosystem to plaintexts modulo $n^s$.
-- source:
--   I. Damgård and M. Jurik, A generalisation, a simplification and some applications of Paillier's probabilistic public-key system, PKC 2001, https://doi.org/10.1007/3-540-44586-2_9, Section 3

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

namespace CityPaillier

/-- **Damgård–Jurik structure theorem (DJ01, §3).** For every `s`, every value
`(1 + n) ^ m r ^ (n ^ s)` is a unit of `ZMod (n ^ (s + 1))`, the map
`(m, r) ↦ (1 + n) ^ m r ^ (n ^ s)` from `ZMod (n ^ s) × (ZMod n)ˣ` to `(ZMod (n ^ (s + 1)))ˣ`
is a bijection, and it is a group homomorphism. -/
theorem dj_bijective (N : Modulus) (s : ℕ) :
    (∀ (m : ZMod (N.n ^ s)) (r : (ZMod N.n)ˣ), IsUnit (djEnc N s m r)) ∧
    (∀ c : (ZMod (N.n ^ (s + 1)))ˣ,
      ∃! x : ZMod (N.n ^ s) × (ZMod N.n)ˣ, djEnc N s x.1 x.2 = c) ∧
    (∀ (m₁ m₂ : ZMod (N.n ^ s)) (r₁ r₂ : (ZMod N.n)ˣ),
      djEnc N s (m₁ + m₂) (r₁ * r₂) = djEnc N s m₁ r₁ * djEnc N s m₂ r₂) := by sorry

end CityPaillier
