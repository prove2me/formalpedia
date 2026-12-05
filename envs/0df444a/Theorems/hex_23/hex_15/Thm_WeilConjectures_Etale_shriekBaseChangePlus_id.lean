-- Prove2me | Theorems.hex_23.hex_15.Thm_WeilConjectures_Etale_shriekBaseChangePlus_id
-- name    : WeilConjectures.Etale.shriekBaseChangePlus_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:13:46.061433+00:00
-- url     : https://prove2.me/theorems/2315be6a-67ca-5478-8be8-36f16903f107
-- title:
--   Base change of $j_!$ for the identity square is normalized on $D^+$
-- statement:
--   For $v_X:X'\to X$ and the cartesian square with identity verticals $1_X$, $1_{X'}$, the base change isomorphism followed by $(1_{X'})_!\cong\mathrm{id}$ equals $v_X^*$ of $(1_X)_!\cong\mathrm{id}$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Additivity (pullPlus)


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "PB" => smallEtalePullback
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.shriekBaseChangePlus_id {X X' : Scheme.{0}} (vX : X' ⟶ X) (h : IsPullback vX (𝟙 X') (𝟙 X) vX)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (shriekBaseChangePlus h).hom.app K ≫ (shriekIdPlus X').hom.app ((pullPlus (PB vX)).obj K) =
      (pullPlus (PB vX)).map ((shriekIdPlus X).hom.app K) := by sorry
