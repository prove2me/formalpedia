-- Prove2me | solution 1 for WeilConjectures.Homological.pseudofunctorExchange_vcomp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:38:12.383037+00:00
-- url     : https://prove2.me/submissions/c71117b7-d77d-462c-8172-252b19efd2f4

import Mathlib
import Theorems.hex_83.hex_ac.Thm_WeilConjectures_Homological_pseudofunctorExchange_vcomp_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.pseudofunctorExchange_vcomp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateWhisker

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]

end MateWhisker

section MateVComp

open TwoSquare

variable {A₁ A₂ B₁ B₂ C₁ C₂ : Type*}
  [Category* A₁]
  [Category* A₂]
  [Category* B₁]
  [Category* B₂]
  [Category* C₁]
  [Category* C₂]

end MateVComp

section Pseudofunctor

universe u v w w'

variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  (P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y))
  (c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g)

variable {P c}

/-- Exchange isomorphisms of a pseudofunctor are compatible with vertical pasting -/
theorem _root_.solution
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {X' X Y' Y Z' Z : S} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
    {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}
    (w₁ : gX ≫ r = r' ≫ gY) (w₂ : gY ≫ q = q' ≫ g) (w : gX ≫ (r ≫ q) = (r' ≫ q') ≫ g) :
    TwoSquare.whiskerRight
        (TwoSquare.vComp (T := P gX) (L := P r') (R := P r) (B := P gY) (L' := P q') (R'' := P q)
          (B'' := P g)
          ((c gX r).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₁) ≫ (c r' gY).hom)
          ((c gY q).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₂) ≫ (c q' g).hom))
        (c r q).hom =
      TwoSquare.whiskerLeft (T := P gX) (L := P (r' ≫ q')) (R := P (r ≫ q)) (B := P g)
        ((c gX (r ≫ q)).inv ≫ eqToHom (congrArg (fun m ↦ P m) w) ≫ (c (r' ≫ q') g).hom)
        (c r' q').hom := by
  ext K
  simpa [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vComp] using
    pseudofunctorExchange_vcomp_app hc w₁ w₂ w K

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {X' X Y' Y Z' Z : Scheme.{0}} {gX : X' ⟶ X} {r : X ⟶ Y} {r' : X' ⟶ Y'} {gY : Y' ⟶ Y}
  {q : Y ⟶ Z} {q' : Y' ⟶ Z'} {g : Z' ⟶ Z}

end WeilConjectures.Etale
end

end
