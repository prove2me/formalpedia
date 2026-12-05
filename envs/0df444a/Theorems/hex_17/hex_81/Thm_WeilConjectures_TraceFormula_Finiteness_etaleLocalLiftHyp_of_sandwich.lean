-- Prove2me | Theorems.hex_17.hex_81.Thm_WeilConjectures_TraceFormula_Finiteness_etaleLocalLiftHyp_of_sandwich
-- name    : WeilConjectures.TraceFormula.Finiteness.etaleLocalLiftHyp_of_sandwich
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:07:06.85675+00:00
-- url     : https://prove2.me/theorems/17812afc-1c76-51e8-83f3-b456926f741d
-- title:
--   Étale-local lifting from one Frobenius factorization
-- statement:
--   Let $b:T'\to T$ over $\mathbb F_p$ and $k:T\to T'$ with $b\circ k$ (in diagrammatic order $b\gg k$) equal to an $N$-th Frobenius of $T'$. Then $b$ has the étale-local lifting property.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrob

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
variable {p}

theorem WeilConjectures.TraceFormula.Finiteness.etaleLocalLiftHyp_of_sandwich {N : ℕ} {T' T : Scheme.{0}} (b : T' ⟶ T)
    (fT : T ⟶ Spec (.of (ZMod p))) (k : T ⟶ T') (FT' : T' ⟶ T')
    (hFT' : IsFrobPow p N (b ≫ fT) FT') (hk' : b ≫ k = FT') : EtaleLocalLiftHyp b := by sorry
