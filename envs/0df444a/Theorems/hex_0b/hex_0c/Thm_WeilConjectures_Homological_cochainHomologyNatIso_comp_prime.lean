-- Prove2me | Theorems.hex_0b.hex_0c.Thm_WeilConjectures_Homological_cochainHomologyNatIso_comp_prime
-- name    : WeilConjectures.Homological.cochainHomologyNatIso_comp_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:50.316756+00:00
-- url     : https://prove2.me/theorems/0b0c2083-1b19-5796-b25c-aa1bfbdf77f2
-- title:
--   Cohomology of a composite of exact functors on complexes, direct form
-- statement:
--   For exact $F$, $G$: $H^i(GFK)\cong GF(H^iK)$ is $H^i(G(FK))\cong G(H^i(FK))$ followed by $G$ of $H^i(FK)\cong F(H^iK)$.
--   For an exact functor $F$: `cHN F i` is the identification $H^i(F(K))\cong F(H^iK)$ on cochain complexes, `dHN F i` the same on the derived category, `exactPlusHomologyNatIso` on $D^+$, and `mapDerivedCategorySingleFunctor`/`exactPlusSingleNatIso` the identifications $F(X[-n])\cong(FX)[-n]$; `derivedSquareIso α`/`plusSquareIso α` are induced by an isomorphism $\alpha:F_1F_2\cong F_3F_4$ of composites of exact functors.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

theorem WeilConjectures.Homological.cochainHomologyNatIso_comp_prime (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : ℤ) (K : CochainComplex C ℤ) :
    (cHN (F ⋙ G) i).hom.app K =
      (cHN G i).hom.app ((F.mapHomologicalComplex _).obj K) ≫ G.map ((cHN F i).hom.app K) := by sorry
