-- Prove2me | solution 1 for WeilConjectures.Homological.pseudofunctorExchange_hcomp_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:14.932823+00:00
-- url     : https://prove2.me/submissions/fc5aa93d-3321-48d6-97b7-399f9241cc5d

import Mathlib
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
# Solution of `WeilConjectures.Homological.pseudofunctorExchange_hcomp_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateHComp

open TwoSquare

variable {CY CY' CY'' CX CX' CX'' : Type*}
  [Category* CY]
  [Category* CY']
  [Category* CY'']
  [Category* CX]
  [Category* CX']
  [Category* CX'']

end MateHComp

section Pseudofunctor

universe u v w w'

variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  {P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y)}
  {c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g}

/-- Exchange isomorphisms of a pseudofunctor and horizontal pasting, componentwise -/
theorem _root_.solution
    (hc : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W),
      (c (r ≫ q) p).hom ≫ Functor.whiskerRight (c r q).hom (P p) ≫
          (Functor.associator _ _ _).hom =
        eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p)) ≫ (c r (q ≫ p)).hom ≫
          Functor.whiskerLeft (P r) (c q p).hom)
    {Y'' Y' Y X'' X' X : S} {h' : Y'' ⟶ Y'} {g' : Y' ⟶ Y} {f'' : Y'' ⟶ X''} {f' : Y' ⟶ X'}
    {f : Y ⟶ X} {h : X'' ⟶ X'} {g : X' ⟶ X}
    (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h) (w : (h' ≫ g') ≫ f = f'' ≫ (h ≫ g))
    (K : D Y'') :
    (P f).map ((c h' g').hom.app K) ≫
        ((c g' f).inv ≫ eqToHom (congrArg (fun m ↦ P m) w₁) ≫ (c f' g).hom).app ((P h').obj K) ≫
        (P g).map (((c h' f').inv ≫ eqToHom (congrArg (fun m ↦ P m) w₂) ≫ (c f'' h).hom).app K) =
      ((c (h' ≫ g') f).inv ≫ eqToHom (congrArg (fun m ↦ P m) w) ≫ (c f'' (h ≫ g)).hom).app K ≫
        (c h g).hom.app ((P f'').obj K) := by
  have hca : ∀ {X Y Z W : S} (r : X ⟶ Y) (q : Y ⟶ Z) (p : Z ⟶ W) (K : D X),
      (c (r ≫ q) p).hom.app K ≫ (P p).map ((c r q).hom.app K) =
        (eqToHom (congrArg (fun m ↦ P m) (Category.assoc r q p))).app K ≫
          (c r (q ≫ p)).hom.app K ≫ (c q p).hom.app ((P r).obj K) := by
    intro X Y Z W r q p K
    simpa using congrArg (fun α ↦ α.app K) (hc r q p)
  have hcb : (c h' (f' ≫ g)).hom.app K ≫ (c f' g).hom.app ((P h').obj K) =
      (eqToHom (congrArg (fun m ↦ P m) (Category.assoc h' f' g).symm)).app K ≫
        (c (h' ≫ f') g).hom.app K ≫ (P g).map ((c h' f').hom.app K) := by
    rw [hca]; simp
  have htl : ∀ {X Y Z : S} {u u' : X ⟶ Y} (e : u = u') (q : Y ⟶ Z) (K : D X),
      (c u q).hom.app K ≫ (P q).map ((eqToHom (congrArg (fun m ↦ P m) e)).app K) =
        (eqToHom (congrArg (fun m ↦ P m) (congrArg (· ≫ q) e))).app K ≫ (c u' q).hom.app K := by
    intro X Y Z u u' e q K
    subst e; simp
  have htr : ∀ {X Y Z : S} (r : X ⟶ Y) {v v' : Y ⟶ Z} (e : v = v') (K : D X),
      (c r v).hom.app K ≫ (eqToHom (congrArg (fun m ↦ P m) e)).app ((P r).obj K) =
        (eqToHom (congrArg (fun m ↦ P m) (congrArg (r ≫ ·) e))).app K ≫ (c r v').hom.app K := by
    intro X Y Z r v v' e K
    subst e; simp
  simp only [NatTrans.comp_app, Category.assoc, Functor.map_comp]
  rw [← cancel_epi ((c (h' ≫ g') f).hom.app K), Iso.hom_inv_id_app_assoc,
    reassoc_of% (hca h' g' f K), Iso.hom_inv_id_app_assoc, reassoc_of% (htr h' w₁ K),
    reassoc_of% hcb, ← (P g).map_comp_assoc ((c h' f').hom.app K), Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% (htl w₂ g K), hca f'' h g K]
  simp only [eqToHom_app, eqToHom_trans_assoc]

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {Y'' Y' Y X'' X' X : Scheme.{0}} {h' : Y'' ⟶ Y'} {g' : Y' ⟶ Y} {f'' : Y'' ⟶ X''}
  {f' : Y' ⟶ X'} {f : Y ⟶ X} {h : X'' ⟶ X'} {g : X' ⟶ X}

end WeilConjectures.Etale
end

end
