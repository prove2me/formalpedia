-- Prove2me | Theorems.hex_37.hex_b7.Thm_CityFHE_lev_cpa
-- name    : CityFHE.lev_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T23:24:37.689653+00:00
-- url     : https://prove2.me/theorems/37b76201-108b-5d59-a8e6-2271c0e68e36
-- title:
--   Leveled FHE is IND-CPA secure without circular security
-- statement:
--   For every homomorphic bit-encryption scheme $E$, every $L$, every $k$ and every $k$-bit IND-CPA adversary $A$ against the leveled scheme $\mathsf{lev}(E,L)$,
--   $$\mathrm{Adv}^{\mathrm{cpa},k}_{\mathsf{lev}(E,L)}(A)\ \le\ \sum_{t<L}\ \sum_{b\in\{0,1\}}\mathrm{Adv}^{\mathrm{cpa},\ell}_E\bigl(\mathsf{levRed}(A,t,b)\bigr)+\mathrm{Adv}^{\mathrm{cpa},k}_E\bigl(\mathsf{levRed0}(A)\bigr).$$
--   Here $\mathsf{levRed}(A,t,b)$ is an $\ell$-bit adversary that uses its challenge key as $\mathsf{pk}_{t+1}$ and its challenge ciphertexts ($\mathsf{sk}_t$ versus $0^\ell$) as $\mathrm{evk}_t$ (with $\mathrm{evk}_j$ real for $j<t$ and encrypting zeros for $j>t$), with $A$'s bit fixed to $b$, and $\mathsf{levRed0}(A)$ embeds its challenge key as $\mathsf{pk}_0$ with every $\mathrm{evk}_j$ encrypting zeros. Only IND-CPA security of $E$ is used.
-- source:
--   C. Gentry, Fully Homomorphic Encryption Using Ideal Lattices, STOC 2009, https://doi.org/10.1145/1536414.1536440 (bootstrappable encryption); C. Gentry, A Fully Homomorphic Encryption Scheme, PhD thesis, Stanford 2009, https://crypto.stanford.edu/craig/craig-thesis.pdf (Chapter 4, bootstrappable encryption)

import Definitions.hex_8d.hex_13.Def_CityFHE

namespace CityFHE

/-- **Leveled FHE without circular security.** For every `k`-bit IND-CPA adversary `A`
against `lev E L`, its advantage is at most the sum over levels `t < L` and challenge bits `b`
of the `ℓ`-bit IND-CPA advantages of `levRed E L A t b`, plus the `k`-bit IND-CPA advantage
of `levRed0 E L A`, all against `E`. -/
theorem lev_cpa (E : HE) (L : ℕ) {k : ℕ} (A : CPAAdv (lev E L).PK (lev E L).CT k) :
    advCPA (lev E L) k A ≤
      ∑ t : Fin L, (advCPA E.toPKE E.ℓ (levRed E L A t false) +
          advCPA E.toPKE E.ℓ (levRed E L A t true)) +
        advCPA E.toPKE k (levRed0 E L A) := by sorry

end CityFHE
