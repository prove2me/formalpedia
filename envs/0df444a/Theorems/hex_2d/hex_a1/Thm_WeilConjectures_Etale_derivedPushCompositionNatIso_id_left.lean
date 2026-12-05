-- Prove2me | Theorems.hex_2d.hex_a1.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_left
-- name    : WeilConjectures.Etale.derivedPushCompositionNatIso_id_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:13:29.907285+00:00
-- url     : https://prove2.me/theorems/2da1db93-f61a-5450-a8b2-a922779950b4
-- title:
--   Normalization of the composition of derived pushforwards on the left
-- statement:
--   For $f:X\to Y$ and $M\in D^+(X)$, $R(f\circ1_X)_*\cong Rf_*R1_{X*}$ followed by $Rf_*$ of $R1_{X*}\cong\mathrm{id}$ is the transport along $f\circ1_X=f$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$ and diagram (3.6.4.1), p. 110, and (3.6.5), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_68.hex_58.Def_WeilConjectures_Etale_PushIdPlus

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso)
open WeilConjectures.Homological
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
variable {X Y : Scheme.{0}}

theorem WeilConjectures.Etale.derivedPushCompositionNatIso_id_left (f : X ⟶ Y)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedPushCompositionNatIso (𝟙 X) f).hom.app M ≫
        (derivedPush f).map ((pushIdPlus X).hom.app M) =
      (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.id_comp f))).app M := by sorry
