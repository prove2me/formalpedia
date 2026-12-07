-- Prove2me | Theorems.hex_07.hex_07.Thm_CityElGamal_hybrid_cca
-- name    : CityElGamal.hybrid_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:05:34.925973+00:00
-- url     : https://prove2.me/theorems/07074a9f-c206-5bb8-b8c4-380c85a4821e
-- title:
--   KEM/DEM composition: IND-CCA KEM + one-time IND-CCA DEM ⇒ IND-CCA PKE
-- statement:
--   Let $E$ be a perfectly correct KEM and $D$ a deterministic DEM whose keys are $E$'s keys. The hybrid scheme encrypts $m$ as $(c_0, D.\mathrm{enc}(k,m))$ where $(c_0,k)=E.\mathrm{encap}(pk;r)$, and decrypts $(c_0,c_1)$ as $E.\mathrm{decap}(sk,c_0)\gg\!\!= D.\mathrm{dec}(\cdot,c_1)$. For every IND-CCA2 adversary $A$ with at most $q_D$ decryption queries,
--   $$\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{hyb}}(A) \le \mathrm{Adv}^{\mathrm{kem}}_E(\mathsf{kemRed}(A,0)) + \mathrm{Adv}^{\mathrm{kem}}_E(\mathsf{kemRed}(A,1)) + \mathrm{Adv}^{\mathrm{dem}}_D(\mathsf{demRed}(A)),$$
--   for the fixed reductions $\mathsf{kemRed}(A,b)$ (embeds the KEM challenge $(c_0^*,k)$, encrypts $m_b$ under $k$, answers queries $(c_0^*,c_1)$ with $D.\mathrm{dec}(k,c_1)$ and others via the decapsulation oracle) and $\mathsf{demRed}(A)$ (generates the KEM keys and $c_0^*$ itself and forwards the DEM part). The DEM notion is one-time IND-CCA with decryption queries allowed both before and after the challenge (the Boneh–Shoup 1CCA notion), which this proof needs.
-- source:
--   R. Cramer and V. Shoup, Design and analysis of practical public-key encryption schemes secure against adaptive chosen ciphertext attack, SIAM J. Comput. 33(1), 2003, §7 (hybrid encryption, KEM/DEM composition), https://eprint.iacr.org/2001/108; D. Boneh and V. Shoup, A Graduate Course in Applied Cryptography, Chapter 11 (hashed ElGamal / ElGamal in the random-oracle model from CDH; one-time CCA-secure DEMs and KEM/DEM hybrid encryption), https://toc.cryptobook.us

import Mathlib
import Definitions.hex_9c.hex_9a.Def_CityElGamal

namespace CityElGamal

/-- KEM/DEM composition (Cramer–Shoup 2003): for a perfectly correct KEM `E` and a DEM
`D`, every IND-CCA2 adversary `A` against the hybrid scheme with at most `qD` decryption
queries satisfies
`Adv^cca(A) ≤ Adv^kem(kemRed A 0) + Adv^kem(kemRed A 1) + Adv^dem(demRed A)`. -/
theorem hybrid_cca (E : KEM) (D : DEM E.K) (hE : E.Correct) (qD : ℕ)
    (A : OAdv E.PK (HybQ E D) (HybR E D) Bool) :
    advCCA (hyb E D) qD A ≤
      advKEM E qD (kemRed E D qD A false) + advKEM E qD (kemRed E D qD A true) +
        advDEM D qD (demRed E D qD A) := by sorry

end CityElGamal
