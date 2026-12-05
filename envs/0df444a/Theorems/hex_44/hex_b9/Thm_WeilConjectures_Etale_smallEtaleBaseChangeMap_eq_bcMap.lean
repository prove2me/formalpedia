-- Prove2me | Theorems.hex_44.hex_b9.Thm_WeilConjectures_Etale_smallEtaleBaseChangeMap_eq_bcMap
-- name    : WeilConjectures.Etale.smallEtaleBaseChangeMap_eq_bcMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:38:48.219527+00:00
-- url     : https://prove2.me/theorems/44b95def-8b65-5f4c-8d63-7b6e13dc7bc7
-- title:
--   Two constructions of the base change map for sheaves agree
-- statement:
--   For a cartesian square $(g',f',f,g)$ of schemes, the base change map $g^*f_*\to f'_*g'^*$ on small étale sheaves defined as a mate (`smallEtaleBaseChangeMap`) equals the one used in the proper base change theorem (`bcMap`).
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.2 (5.2.2.1), p. 221. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_17.Def_WeilConjectures_Etale_MapHomotopyCategoryPlusExchange

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Homological
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

theorem WeilConjectures.Etale.smallEtaleBaseChangeMap_eq_bcMap (h : IsPullback g' f' f g) :
    smallEtaleBaseChangeMap h.w = bcMap h := by sorry
