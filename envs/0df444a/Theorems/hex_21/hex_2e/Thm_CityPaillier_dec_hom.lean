-- Prove2me | Theorems.hex_21.hex_2e.Thm_CityPaillier_dec_hom
-- name    : CityPaillier.dec_hom
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:04:02.374331+00:00
-- url     : https://prove2.me/theorems/212e3c82-76b2-5915-a032-1587aa875e84
-- title:
--   Homomorphic properties of Paillier decryption and change of base
-- statement:
--   Throughout, $n = pq$ for distinct primes $p, q$ with $\gcd(n,(p-1)(q-1)) = 1$, $\lambda = \operatorname{lcm}(p-1,q-1)$ and $L(u) = \lfloor (u-1)/n\rfloor$. Let $g$ be an admissible base and $\mathcal D_g(c) = L(c^\lambda \bmod n^2)\cdot L(g^\lambda \bmod n^2)^{-1} \bmod n$. For all units $c, c_1, c_2$ of $\mathbb Z/n^2$, all $k \in \mathbb N$ and all $r \in (\mathbb Z/n)^*$:
--
--   $$\mathcal D_g(c_1c_2) = \mathcal D_g(c_1) + \mathcal D_g(c_2),\quad \mathcal D_g(c^k) = k\,\mathcal D_g(c),\quad \mathcal D_g(c\,r^n) = \mathcal D_g(c),$$
--
--   and for every second admissible base $g'$, $\mathcal D_g(c) = \mathcal D_{g'}(c)\cdot \mathcal D_g(g')$ (change of base for residuosity classes, $[[c]]_g = [[c]]_{g'}[[g']]_g$).
--
--   These are the additive homomorphism, re-randomisation and base-independence properties of Paillier's classes.
-- source:
--   P. Paillier, Public-key cryptosystems based on composite degree residuosity classes, EUROCRYPT 1999, https://doi.org/10.1007/3-540-48910-X_16, Section 3 (properties of classes, base change) and Section 7 (homomorphic properties)

import Mathlib
import Definitions.hex_d0.hex_8c.Def_CityPaillier

namespace CityPaillier

/-- **Homomorphic properties of decryption.** For an admissible base `g`, decryption is a
group homomorphism `(ZMod (n ^ 2))ˣ → ZMod n` (products of ciphertexts decrypt to sums, powers
to multiples), multiplying by an `n`-th power `r ^ n` re-randomises without changing the
plaintext, and for a second admissible base `g'` classes change base as
`[[c]]_g = [[c]]_{g'} · [[g']]_g` (Pai99, §3). -/
theorem dec_hom (N : Modulus) (g : ZMod (N.n ^ 2)) (hg : ValidBase N g) :
    (∀ c₁ c₂ : (ZMod (N.n ^ 2))ˣ,
      dec N g ((c₁ : ZMod (N.n ^ 2)) * (c₂ : ZMod (N.n ^ 2))) = dec N g c₁ + dec N g c₂) ∧
    (∀ (c : (ZMod (N.n ^ 2))ˣ) (k : ℕ), dec N g ((c : ZMod (N.n ^ 2)) ^ k) = k * dec N g c) ∧
    (∀ (c : (ZMod (N.n ^ 2))ˣ) (r : (ZMod N.n)ˣ),
      dec N g ((c : ZMod (N.n ^ 2)) * liftU 2 r ^ N.n) = dec N g c) ∧
    (∀ g' : ZMod (N.n ^ 2), ValidBase N g' → ∀ c : (ZMod (N.n ^ 2))ˣ,
      dec N g c = dec N g' c * dec N g g') := by sorry

end CityPaillier
