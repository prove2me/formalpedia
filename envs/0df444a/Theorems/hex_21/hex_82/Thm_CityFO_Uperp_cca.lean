-- Prove2me | Theorems.hex_21.hex_82.Thm_CityFO_Uperp_cca
-- name    : CityFO.Uperp_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:16:02.616565+00:00
-- url     : https://prove2.me/theorems/2182bb24-32c0-50c4-89fa-9a1bfefa7d88
-- title:
--   U^⊥: OW-PCVA implies IND-CCA
-- statement:
--   For every PKE family $F$ (possibly using an auxiliary random oracle $g$) and every IND-CCA adversary $B$ against the KEM $\mathsf U^{\perp}[F,H]$ making at most $q_G$, $q_H$, $q_D$ queries to $g$, $H$ and decapsulation, the fixed reduction $\mathsf{redU}_{\mathrm{true}}(B)$ makes at most $q_G$ queries to $g$, $q_H$ to PCO and $q_D$ to CVO, and $$\mathrm{Adv}^{\mathrm{ind\text{-}cca}}_{\mathsf U^{\perp}[F]}(B)\le\varepsilon_F+\mathrm{Adv}^{\mathrm{ow\text{-}pcva}}_F(\mathsf{redU}_{\mathrm{true}}(B)),$$ with $\varepsilon_F$ the average decryption failure of $F$ and the advantage $|\Pr_0-\Pr_1|$.
-- source:
--   D. Hofheinz, K. Hövelmanns, E. Kiltz, A modular analysis of the Fujisaki–Okamoto transformation, TCC 2017, https://eprint.iacr.org/2017/604 (§3.2, theorem for U^⊥; explicit decryption-failure term added)

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

namespace CityFO

/-- **U^⊥: OW-PCVA ⇒ IND-CCA (HHK17, §3.2).** For every scheme family `F` (possibly using an
auxiliary random oracle `g`) and every IND-CCA adversary against `U^⊥[F, H]` making at most
`q_G`, `q_H`, `q_D` queries to `g`, `H` and decapsulation, the fixed reduction `redU true B`
makes at most `q_G` queries to `g`, `q_H` to PCO and `q_D` to CVO, and
`Adv^{ind-cca}(B) ≤ ε_F + Adv^{ow-pcva}_F(redU true B)`, where `ε_F` is the average
decryption failure of `F`. -/
theorem Uperp_cca {KC RC PK SK M CT K X Y : Type} [DecidableEq X] [Fintype X] [Fintype Y]
    [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT]
    [DecidableEq CT] [Fintype K] [Nonempty K] (F : (X → Y) → PKE KC RC PK SK M CT)
    (qG qH qD : ℕ) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) (hD : B.Bounded kIsD qD) :
    (redU true B).Bounded owIsG qG ∧ (redU true B).Bounded owIsP qH ∧
      (redU true B).Bounded owIsV qD ∧
      advCCA (Uperp F) B ≤ failAvg F + advOW F (redU true B) := by sorry
end CityFO
