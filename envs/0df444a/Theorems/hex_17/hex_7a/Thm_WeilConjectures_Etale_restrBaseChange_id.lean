-- Prove2me | Theorems.hex_17.hex_7a.Thm_WeilConjectures_Etale_restrBaseChange_id
-- name    : WeilConjectures.Etale.restrBaseChange_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:13:36.922021+00:00
-- url     : https://prove2.me/theorems/177adc0e-9ead-5a52-aa93-13c3a82744ee
-- title:
--   Restriction base change of the trivial square is the identification $1_*\cong\mathrm{id}$
-- statement:
--   Let $k:Y\to Q$ be étale and $w$ the commutative square $1_Q\circ k=k\circ 1_Y$. For every bounded-below complex $M$ of abelian étale sheaves on $Q$ (an object of $D^+$), the restriction base change map of the square (`restrBaseChange w`) followed by the identification $R(1_Y)_*\cong\mathrm{id}$ (`pushIdPlus Y`) at $k^*M$ equals $k^*$ applied to the identification $R(1_Q)_*M\cong M$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), pp. 118–119. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus
import Definitions.hex_98.hex_4d.Def_WeilConjectures_Etale_RestrDerivedAdj

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.restrBaseChange_id {Y Q : Scheme.{0}} (k : Y ⟶ Q) [Etale k] (w : k ≫ 𝟙 Q = 𝟙 Y ≫ k)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf Q)) :
    (restrBaseChange w).app M ≫ (pushIdPlus Y).hom.app ((pullPlus (restr k)).obj M) =
      (pullPlus (restr k)).map ((pushIdPlus Q).hom.app M) := by sorry
