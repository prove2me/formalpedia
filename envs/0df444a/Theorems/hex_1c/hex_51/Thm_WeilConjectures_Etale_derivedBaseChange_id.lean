-- Prove2me | Theorems.hex_1c.hex_51.Thm_WeilConjectures_Etale_derivedBaseChange_id
-- name    : WeilConjectures.Etale.derivedBaseChange_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:13:31.88438+00:00
-- url     : https://prove2.me/theorems/1c51d3de-565d-56f4-8381-65dcbb020130
-- title:
--   The derived base change map of the identity square is normalized
-- statement:
--   For $v_X:X'\to X$ and the square $v_X1_X=1_{X'}v_X$, the derived base change map followed by $R1_{X'*}\cong\mathrm{id}$ equals $v_X^*$ of $R1_{X*}\cong\mathrm{id}$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


open WeilConjectures.Homological
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X X' : Scheme.{0}}

theorem WeilConjectures.Etale.derivedBaseChange_id (vX : X' ⟶ X) (w : vX ≫ 𝟙 X = 𝟙 X' ≫ vX)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedBaseChange w).app M ≫ (pushIdPlus X').hom.app ((derivedPull vX).obj M) =
      (derivedPull vX).map ((pushIdPlus X).hom.app M) := by sorry
