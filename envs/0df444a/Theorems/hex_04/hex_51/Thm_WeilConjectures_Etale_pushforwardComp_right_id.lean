-- Prove2me | Theorems.hex_04.hex_51.Thm_WeilConjectures_Etale_pushforwardComp_right_id
-- name    : WeilConjectures.Etale.pushforwardComp_right_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:13.832275+00:00
-- url     : https://prove2.me/theorems/0451598e-46e6-5992-b0d3-68b8c71ed21a
-- title:
--   The composition isomorphism of pushforwards with an identity
-- statement:
--   For $f:X\to Y$, $(f\circ1_Y)_*\cong 1_{Y*}f_*$ followed by the transport along $f\circ1_Y=f$ is $f_*$ applied to $1_{Y*}\cong\mathrm{id}$ followed by the unitor.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "PF" => smallEtalePushforward
variable {X Y X' : Scheme.{0}}

theorem WeilConjectures.Etale.pushforwardComp_right_id (f : X ⟶ Y) :
    (smallEtalePushforwardComp f (𝟙 Y)).hom ≫
        eqToHom (congrArg (fun a : X ⟶ Y ↦ PF a) (Category.comp_id f)) =
      (Functor.isoWhiskerLeft (PF f) (smallEtalePushforwardId Y) ≪≫ Functor.rightUnitor (PF f)).hom := by sorry
