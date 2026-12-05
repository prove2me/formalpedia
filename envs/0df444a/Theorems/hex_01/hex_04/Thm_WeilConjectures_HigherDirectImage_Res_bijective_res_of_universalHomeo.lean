-- Prove2me | Theorems.hex_01.hex_04.Thm_WeilConjectures_HigherDirectImage_Res_bijective_res_of_universalHomeo
-- name    : WeilConjectures.HigherDirectImage.Res.bijective_res_of_universalHomeo
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:17.376758+00:00
-- url     : https://prove2.me/theorems/0104695a-0c11-58c6-9d00-60ef5ba2ba5b
-- title:
--   Étale cohomology is invariant under universal homeomorphisms (all sheaves)
-- statement:
--   Let $g:Y\to X$ be integral, universally injective and surjective. For every abelian sheaf $F$ on the small étale site of $X$ and every $q$, restriction $H^q(X,F)\to H^q(Y,g^*F)$ is bijective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 45.4 (tag 03SI), topological invariance of étale cohomology, p. 67. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Proposition 3.12 and Corollary 3.13, p. 34 (PDF p. 50). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{u}} (g : Y ⟶ X)
variable [IsIntegralHom g] [UniversallyInjective g] [Surjective g]

theorem WeilConjectures.HigherDirectImage.Res.bijective_res_of_universalHomeo (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective (GabberAffine.res g F q) := by sorry
