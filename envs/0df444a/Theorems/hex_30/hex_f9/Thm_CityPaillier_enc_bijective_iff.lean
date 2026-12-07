-- Prove2me | Theorems.hex_30.hex_f9.Thm_CityPaillier_enc_bijective_iff
-- name    : CityPaillier.enc_bijective_iff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:03.832944+00:00
-- url     : https://prove2.me/theorems/30f924f3-1b1e-5b2f-a8b3-adb184b04618
-- title:
--   Paillier encryption is a bijection $\mathbb Z_n\times\mathbb Z_n^*\to\mathbb Z_{n^2}^*$ iff $g$ is admissible
-- statement:
--   Throughout, $n = pq$ for distinct primes $p, q$ with $\gcd(n,(p-1)(q-1)) = 1$, $\lambda = \operatorname{lcm}(p-1,q-1)$ and $L(u) = \lfloor (u-1)/n\rfloor$. Let $g$ be a unit modulo $n^2$ and $\mathcal E_g(m, r) = g^m r^n \bmod n^2$ for $m \in \mathbb Z/n$, $r \in (\mathbb Z/n)^*$ (with $r$ lifted via its representative in $[0,n)$). Then every $\mathcal E_g(m,r)$ is a unit, and
--
--   $$\mathcal E_g : \mathbb Z/n \times (\mathbb Z/n)^* \to (\mathbb Z/n^2)^* \text{ is bijective} \iff \gcd\big(L(g^\lambda \bmod n^2),\, n\big) = 1.$$
--
--   This is Paillier's characterisation of the admissible bases $g$ (those whose order is a nonzero multiple of $n$); it shows every unit has a unique class $[[w]]_g \in \mathbb Z/n$.
-- source:
--   P. Paillier, Public-key cryptosystems based on composite degree residuosity classes, EUROCRYPT 1999, https://doi.org/10.1007/3-540-48910-X_16, Section 2 (the characterisation of the bases $g \in \mathcal B$)

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

namespace CityPaillier

/-- **Bijectivity of Paillier encryption (Pai99, §2).** For a unit `g ∈ ZMod (n ^ 2)`, every
ciphertext `g ^ m * r ^ n` is a unit, and the map `(m, r) ↦ g ^ m * r ^ n` from
`ZMod n × (ZMod n)ˣ` to `(ZMod (n ^ 2))ˣ` is a bijection if and only if `g` is an admissible
base (`L(g ^ λ)` is prime to `n`). -/
theorem enc_bijective_iff (N : Modulus) (g : ZMod (N.n ^ 2)) (hg : IsUnit g) :
    (∀ (m : ZMod N.n) (r : (ZMod N.n)ˣ), IsUnit (enc N g m r)) ∧
    ((∀ c : (ZMod (N.n ^ 2))ˣ, ∃! x : ZMod N.n × (ZMod N.n)ˣ, enc N g x.1 x.2 = c) ↔
      ValidBase N g) := by sorry

end CityPaillier
