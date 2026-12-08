-- Prove2me | Theorems.hex_32.hex_31.Thm_CityFO_Unotperp_cca
-- name    : CityFO.Unotperp_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:16:02.357059+00:00
-- url     : https://prove2.me/theorems/3231504a-2595-5595-9d4f-4ac95674d87f
-- title:
--   U^⊥̸: OW-PCA implies IND-CCA
-- statement:
--   For every PKE family $F$ and every IND-CCA adversary $B$ against the KEM $\mathsf U^{\not\perp}[F,H]$ (implicit rejection) making at most $q_G$ queries to $g$ and $q_H$ to $H$ (any number of decapsulation queries), the fixed reduction $\mathsf{redU}_{\mathrm{false}}(B)$ makes at most $q_G$ queries to $g$, $q_H$ to PCO and none to CVO, and $$\mathrm{Adv}^{\mathrm{ind\text{-}cca}}_{\mathsf U^{\not\perp}[F]}(B)\le\frac{q_H}{|M|}+\varepsilon_F+\mathrm{Adv}^{\mathrm{ow\text{-}pca}}_F(\mathsf{redU}_{\mathrm{false}}(B)).$$
-- source:
--   D. Hofheinz, K. Hövelmanns, E. Kiltz, A modular analysis of the Fujisaki–Okamoto transformation, TCC 2017, https://eprint.iacr.org/2017/604 (§3.2, theorem for U^⊥̸; explicit decryption-failure term added)

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **U^⊥̸: OW-PCA ⇒ IND-CCA (HHK17, §3.2).** For every scheme family `F` and every IND-CCA
adversary against `U^⊥̸[F, H]` making at most `q_G` queries to `g` and `q_H` to `H` (and any
number of decapsulation queries), the fixed reduction `redU false B` makes at most `q_G`
queries to `g`, `q_H` to PCO and none to CVO, and
`Adv^{ind-cca}(B) ≤ q_H / |M| + ε_F + Adv^{ow-pca}_F(redU false B)`. -/
theorem Unotperp_cca {KC RC PK SK M CT K X Y : Type} [DecidableEq X] [Fintype X] [Fintype Y]
    [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT]
    [DecidableEq CT] [Fintype K] [Nonempty K] (F : (X → Y) → PKE KC RC PK SK M CT)
    (qG qH : ℕ) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) :
    (redU false B).Bounded owIsG qG ∧ (redU false B).Bounded owIsP qH ∧
      (redU false B).Bounded owIsV 0 ∧
      advCCA (Unp F) B ≤ (qH : ℝ) / Fintype.card M + failAvg F + advOW F (redU false B) := by
  sorry
end CityFO
