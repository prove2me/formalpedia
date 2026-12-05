-- Prove2me | solution 1 for WeilConjectures.CurveTrace.FrameClass.Monodromy.stalkPullback_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T06:13:46.831471+00:00
-- url     : https://prove2.me/submissions/8a065133-0e00-49f9-ac0c-8fbcb0c41681

import Mathlib
import Theorems.hex_4b.hex_af.Thm_WeilConjectures_CurveTrace_FrameClass_Monodromy_fibreComp_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.FrameClass.Monodromy.stalkPullback_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.FrameClass.Monodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
  (F : SmallEtaleAbelianSheaf X)

theorem pullbackComposition_unit :
    (smallEtalePullbackPushforwardAdjunction (g ≫ f)).unit.app F ≫
      (smallEtalePushforward (g ≫ f)).map ((smallEtalePullbackComp g f).hom.app F) =
    (smallEtalePullbackPushforwardAdjunction f).unit.app F ≫
      (smallEtalePushforward f).map
        ((smallEtalePullbackPushforwardAdjunction g).unit.app ((smallEtalePullback f).obj F)) ≫
      (smallEtalePushforwardComp g f).hom.app
        ((smallEtalePullback g).obj ((smallEtalePullback f).obj F)) := by
  have h := unit_conjugateEquiv
    ((smallEtalePullbackPushforwardAdjunction f).comp (smallEtalePullbackPushforwardAdjunction g))
    (smallEtalePullbackPushforwardAdjunction (g ≫ f)) (smallEtalePullbackComp g f).hom F
  have hc : conjugateEquiv
      ((smallEtalePullbackPushforwardAdjunction f).comp (smallEtalePullbackPushforwardAdjunction g))
      (smallEtalePullbackPushforwardAdjunction (g ≫ f)) (smallEtalePullbackComp g f).hom =
        (smallEtalePushforwardComp g f).hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  rw [hc] at h
  exact h.symm

theorem pullbackComposition_unit_sections (V : X.Etale) :
    ((smallEtalePullbackPushforwardAdjunction (g ≫ f)).unit.app F).hom.app (op V) ≫
      ((smallEtalePullbackComp g f).hom.app F).hom.app
        (op ((smallEtaleBaseChange (g ≫ f)).obj V)) =
    ((smallEtalePullbackPushforwardAdjunction f).unit.app F).hom.app (op V) ≫
      ((smallEtalePullbackPushforwardAdjunction g).unit.app ((smallEtalePullback f).obj F)).hom.app
        (op ((smallEtaleBaseChange f).obj V)) ≫
      ((smallEtalePullback g).obj ((smallEtalePullback f).obj F)).obj.map
        ((CohPb.bcComp g f).hom.app V).op := by
  exact congrArg (fun a => a.hom.app (op V)) (pullbackComposition_unit f g F)

end WeilConjectures.CurveTrace.FrameClass.Monodromy
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.FrameClass.Monodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

theorem germ_transport {X : Scheme.{0}} (F : SmallEtaleAbelianSheaf X)
    {s s' : Spec (.of Ω) ⟶ X} (h : s = s') (V : X.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V)
    (x' : (Scheme.pointSmallEtale s').fiber.obj V) (hx : x.left = x'.left) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x F.obj ≫
      eqToHom (congrArg (fun q => (Scheme.pointSmallEtale q).sheafFiber.obj F) h) =
        (Scheme.pointSmallEtale s').toPresheafFiber V x' F.obj := by
  subst s'
  have H : x = x' := Over.OverMorphism.ext hx
  subst x'
  simp

variable {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
  (s : Spec (.of Ω) ⟶ Z) (F : SmallEtaleAbelianSheaf X)

end WeilConjectures.CurveTrace.FrameClass.Monodromy
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.FrameClass.Monodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
variable {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
  (s : Spec (.of Ω) ⟶ Z) (F : SmallEtaleAbelianSheaf X)

/-- Stalks of pullbacks along a composite -/
theorem _root_.solution :
    eqToHom (congrArg (fun q => (Scheme.pointSmallEtale q).sheafFiber.obj F) (Category.assoc s g f)) ≫
      (sheafFiberPullbackIso (g ≫ f) s).hom.app F ≫
        (Scheme.pointSmallEtale s).sheafFiber.map ((smallEtalePullbackComp g f).hom.app F) =
    (sheafFiberPullbackIso f (s ≫ g)).hom.app F ≫
      (sheafFiberPullbackIso g s).hom.app ((smallEtalePullback f).obj F) := by
  apply (Scheme.pointSmallEtale ((s ≫ g) ≫ f)).presheafFiber_hom_ext
  intro V x
  let x' : (Scheme.pointSmallEtale (s ≫ g ≫ f)).fiber.obj V :=
    Over.homMk x.left ((Over.w x).trans (Category.assoc s g f))
  erw [← Category.assoc, ← Category.assoc, germ_transport F (Category.assoc s g f) V x x' rfl]
  erw [toPresheafFiber_sheafFiberPullbackIso_hom (g ≫ f) s F V x']
  erw [Category.assoc, (Scheme.pointSmallEtale s).toPresheafFiber_naturality
    ((smallEtalePullbackComp g f).hom.app F).hom ((smallEtaleBaseChange (g ≫ f)).obj V)
      (fiberCompEquiv (g ≫ f) s V x')]
  erw [← Category.assoc, pullbackComposition_unit_sections f g F V]
  erw [Category.assoc, Category.assoc, (Scheme.pointSmallEtale s).toPresheafFiber_w
    ((CohPb.bcComp g f).hom.app V) (fiberCompEquiv (g ≫ f) s V x')
      ((smallEtalePullback g).obj ((smallEtalePullback f).obj F)).obj]
  erw [fibreComp_comp f g s V x]
  conv_rhs => rw [← Category.assoc]
  erw [toPresheafFiber_sheafFiberPullbackIso_hom f (s ≫ g) F V x]
  conv_rhs => rw [Category.assoc]
  erw [toPresheafFiber_sheafFiberPullbackIso_hom g s ((smallEtalePullback f).obj F)
    ((smallEtaleBaseChange f).obj V) (fiberCompEquiv f (s ≫ g) V x)]
  rfl

end WeilConjectures.CurveTrace.FrameClass.Monodromy
end

end
