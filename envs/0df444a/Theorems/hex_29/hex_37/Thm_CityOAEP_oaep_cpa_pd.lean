-- Prove2me | Theorems.hex_29.hex_37.Thm_CityOAEP_oaep_cpa_pd
-- name    : CityOAEP.oaep_cpa_pd
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.128311+00:00
-- url     : https://prove2.me/theorems/293701a6-f2d2-529c-a1d8-eacf2a38a12c
-- title:
--   OAEP is IND-CPA under set partial-domain one-wayness
-- statement:
--   Let $F$ be a correct trapdoor-permutation family on $(M\times Z)\times R$. For all $q_G,q_H$ and every adversary $A$ making at most $q_G$ $G$-queries, $q_H$ $H$-queries and no decryption queries,
--   $$\mathrm{Adv}^{\mathrm{cpa}}_{\mathrm{OAEP}}(A)\le 2\,\mathrm{Adv}^{\mathrm{s\text{-}pd\text{-}ow}}_{q_H}(\mathsf{pdRed}(A))+\frac{2q_G}{|R|},$$
--   where $\mathsf{pdRed}(A)$ runs $A$ with the inversion instance as challenge ciphertext and outputs the list of $A$'s $H$-queries.
--
--   **Formalization Note** $M,Z,R$ are finite additive groups (bit strings with XOR are the case of $\mathbb F_2$-vector spaces). Probabilities are normalized counts over finite coin types (`prob`). The random oracles are uniformly random functions sampled with the game's coins. Budgets are enforced by the game: only the first $q_G,q_{H'},q_H,q_D$ queries of each kind are answered. The advantage is $|\Pr[A\to1\mid b=0]-\Pr[A\to1\mid b=1]|=2|\Pr[\text{win}]-\tfrac12|$, so every term of the paper's bound is doubled. The reductions are fixed definitions in `Def_CityOAEP`, applied to the quantified $F$ and $A$.
-- source:
--   E. Fujisaki, T. Okamoto, D. Pointcheval, J. Stern, RSA-OAEP is secure under the RSA assumption, CRYPTO 2001 / J. Cryptology 17(2), 2004, https://eprint.iacr.org/2000/061 (Theorem 1 with $q_D=0$)

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP

/-- **OAEP is IND-CPA under set partial-domain one-wayness** (FOPS01, Theorem 1 with
`q_D = 0`). For a correct trapdoor permutation `F` and every adversary `A` with at most
`qG` answered `G`-queries, `qH` answered `H`-queries and no decryption queries,
`Adv^{cpa}(A) ≤ 2 · Adv^{s-pd-ow}_{qH}(pdRed A) + 2 qG / |R|`, where the fixed inverter
`pdRed` outputs `A`'s `H`-queries. -/
theorem oaep_cpa_pd {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤
      2 * advSPDOW F qH (pdRed F qG qH 0 A) + 2 * (qG : ℝ) / Fintype.card R := by
  sorry

end CityOAEP
