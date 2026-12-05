-- Prove2me | Theorems.hex_07.hex_2b.Thm_WeilConjectures_Etale_bijective_toPresheafFiber_top_strictlyHenselian
-- name    : WeilConjectures.Etale.bijective_toPresheafFiber_top_strictlyHenselian
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:59:13.182534+00:00
-- url     : https://prove2.me/theorems/072bdd25-7d92-5fe0-aaee-6d219c3023c3
-- title:
--   Global sections equal the closed stalk over a strictly henselian ring
-- statement:
--   Let $R$ be a strictly henselian local ring and $c:R\to\Omega$ a ring map to a separably closed field whose kernel is the maximal ideal (a geometric point over the closed point). For every abelian sheaf $F$ on $\operatorname{Spec}(R)_{\mathrm{et}}$, the map from $F(\operatorname{Spec}R)$ to the stalk of $F$ at the geometric point $\operatorname{Spec}\Omega\to\operatorname{Spec}R$ is bijective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.1 (tag 03QO): over a strictly henselian local ring $\Gamma(S,F)=F_{\bar s}$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing Opposite FiniteFields.Etale WeilConjectures.Etale

theorem WeilConjectures.Etale.bijective_toPresheafFiber_top_strictlyHenselian {R : Type} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (c : R →+* Ω) (hc : ∀ r : R, c r = 0 ↔ r ∈ maximalIdeal R)
    (F : SmallEtaleAbelianSheaf (Spec (.of R))) :
    Function.Bijective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).toPresheafFiber
      (topEtale (Spec (.of R))) (topPt (s := Spec.map (CommRingCat.ofHom c))) F.obj) := by sorry
