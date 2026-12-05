-- Prove2me | Theorems.hex_3d.hex_22.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_right
-- name    : WeilConjectures.Etale.derivedPushCompositionNatIso_id_right
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:13:31.184053+00:00
-- url     : https://prove2.me/theorems/3d2259be-3ca5-5f92-92e7-ab38f1cd6c5d
-- title:
--   Normalization of the composition of derived pushforwards on the right
-- statement:
--   For $f:X\to Y$ and $M\in D^+(X)$, $R(1_Y\circ f)_*\cong R1_{Y*}Rf_*$ followed by $R1_{Y*}\cong\mathrm{id}$ is the transport along $1_Y\circ f=f$.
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

theorem WeilConjectures.Etale.derivedPushCompositionNatIso_id_right (f : X ⟶ Y)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedPushCompositionNatIso f (𝟙 Y)).hom.app M ≫
        (pushIdPlus Y).hom.app ((derivedPush f).obj M) =
      (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.comp_id f))).app M := by sorry
