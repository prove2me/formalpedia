-- Prove2me | Theorems.hex_2e.hex_8e.Thm_CityFO_fo_composite
-- name    : CityFO.fo_composite
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:16:02.235084+00:00
-- url     : https://prove2.me/theorems/2e8eb56e-830d-5d60-9ab2-46fd4d0db0fd
-- title:
--   FO^⊥̸: OW-CPA implies IND-CCA
-- statement:
--   Let $E$ be a PKE with correctness error $\delta$. For every IND-CCA adversary $B$ against the KEM $\mathsf{FO}^{\not\perp}[E]=\mathsf U^{\not\perp}[\mathsf T[E,G],H]$ making at most $q_G$ queries to $G$ and $q_H$ to $H$ (any number of decapsulation queries), $$\mathrm{Adv}^{\mathrm{ind\text{-}cca}}(B)\le\frac{q_H}{|M|}+(q_G+q_H+2)\delta+(q_G+q_H+1)\,\mathrm{Adv}^{\mathrm{ow\text{-}cpa}}_E(\mathsf{foRed}(B)),$$ with $\mathsf{foRed}=\mathsf{redT}\circ\mathsf{redU}_{\mathrm{false}}$.
-- source:
--   D. Hofheinz, K. Hövelmanns, E. Kiltz, A modular analysis of the Fujisaki–Okamoto transformation, TCC 2017, https://eprint.iacr.org/2017/604 (§3.3, FO^⊥̸ = U^⊥̸ ∘ T; constants our own conservative accounting)

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **FO^⊥̸ = U^⊥̸ ∘ T: OW-CPA ⇒ IND-CCA (HHK17, §3.3).** For every scheme `E` with
correctness error `δ` and every IND-CCA adversary against the KEM `U^⊥̸[T[E, G], H]` making
at most `q_G` queries to `G` and `q_H` to `H` (any number of decapsulation queries),
`Adv^{ind-cca}(B) ≤ q_H/|M| + (q_G + q_H + 2)·δ + (q_G + q_H + 1)·Adv^{ow-cpa}_E(foRed B)`. -/
theorem fo_composite {KC RC PK SK M CT K : Type} [Fintype KC] [Fintype RC] [Nonempty RC]
    [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT] [DecidableEq CT] [Fintype K]
    [Nonempty K] (E : PKE KC RC PK SK M CT) (qG qH : ℕ)
    (B : OAdv (PK × CT × K) (KQ M (M × CT) CT) (KR RC K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) :
    advCCA (Unp (TF E)) B ≤
      (qH : ℝ) / Fintype.card M + (qG + qH + 2 : ℝ) * corrErr E +
        (qG + qH + 1 : ℝ) * advOWCPA E (foRed E false (qG + qH) B) := by sorry
end CityFO
