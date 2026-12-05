-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ConstantBaseChange.bcMap_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T05:50:13.912266+00:00
-- url     : https://prove2.me/submissions/11f5a489-5b46-4693-9244-a39c4a41ec21

import Mathlib
import Definitions.hex_eb.hex_44.Def_WeilConjectures_CurveTrace_ConstantBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ConstantBaseChange.bcMap_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem constIso_comp_inv (A : Ab.{1}) :
    (constIso f A).inv ≫ (smallEtalePullback f).map (constIso g A).inv =
      (constIso (f ≫ g) A).inv ≫ (smallEtalePullbackComp f g).hom.app (const Z A) := by
  exact (WeilConjectures.Etale.constIso_comp_inv g f A).symm

end WeilConjectures.CurveTrace
end

end

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

section Transport
variable {W X Y : Scheme.{0}}

@[reassoc]
theorem pull_map_eqToHom {u v : W ⟶ X} (e : u = v) {B B' : SmallEtaleAbelianSheaf X} (x : B ⟶ B') :
    (smallEtalePullback u).map x ≫ eqToHom (congrArg (fun d => (smallEtalePullback d).obj B') e) =
      eqToHom (congrArg (fun d => (smallEtalePullback d).obj B) e) ≫ (smallEtalePullback v).map x := by
  subst e
  simp

end Transport

variable {X Y X' Y' : Scheme.{0}}
  {f : Y ⟶ X}
  {f' : Y' ⟶ X'}
  {g' : Y' ⟶ Y}

end WeilConjectures.CurveTrace.Twist
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ConstantBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "adj" => smallEtalePullbackPushforwardAdjunction

theorem constIso_hom_eqToHom {W X : Scheme.{0}} {u v : W ⟶ X} (e : u = v) (A : Ab.{1}) :
    eqToHom (congrArg (fun d => (smallEtalePullback d).obj (const X A)) e) ≫ (constIso v A).hom =
      (constIso u A).hom := by
  subst e
  simp

theorem constIso_comp_hom {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Ab.{1}) :
    (smallEtalePullback f).map (constIso g A).hom ≫ (constIso f A).hom =
      (smallEtalePullbackComp f g).inv.app (const Z A) ≫ (constIso (f ≫ g) A).hom := by
  have e := WeilConjectures.CurveTrace.constIso_comp_inv f g A
  rw [← cancel_epi ((smallEtalePullbackComp f g).hom.app (const Z A)), Iso.hom_inv_id_app_assoc]
  rw [← cancel_epi (constIso (f ≫ g) A).inv, Iso.inv_hom_id, ← reassoc_of% e,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id]

theorem can_counit {X Y : Scheme.{0}} (f : Y ⟶ X) (A : Ab.{1}) :
    (smallEtalePullback f).map (can f A) ≫ (adj f).counit.app (const Y A) = (constIso f A).hom := by
  rw [can, CategoryTheory.Functor.map_comp, Category.assoc]
  erw [(adj f).counit.naturality (constIso f A).hom]
  rw [← Category.assoc, (adj f).left_triangle_components, Category.id_comp]
  rfl

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

/-- The canonical map of constant sheaves commutes with base change -/
theorem _root_.solution (A : Ab.{1}) :
    (smallEtalePullback g).map (can f A) ≫ (bcMap h).app (const Y A) ≫
        (smallEtalePushforward f').map (constIso g' A).hom =
      (constIso g A).hom ≫ can f' A := by
  apply ((adj f').homEquiv _ _).symm.injective
  simp only [can, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_comp, Category.assoc]
  erw [(adj f').counit.naturality (constIso g' A).hom]
  have hc := can_counit f' A
  simp only [can, CategoryTheory.Functor.map_comp, Category.assoc] at hc
  erw [hc]
  have bc := WeilConjectures.HigherDirectImage.Res.bc_counit h (const Y A)
  have bc' : (smallEtalePullback f').map ((bcMap h).app (const Y A)) ≫
      (adj f').counit.app ((smallEtalePullback g').obj (const Y A)) =
      (smallEtalePullbackComp f' g).inv.app _ ≫
        eqToHom (congrArg (fun c ↦ (smallEtalePullback c).obj ((smallEtalePushforward f).obj (const Y A)))
          h.w.symm) ≫ (smallEtalePullbackComp g' f).hom.app _ ≫
        (smallEtalePullback g').map ((adj f).counit.app (const Y A)) := by
    rw [bc, Iso.inv_hom_id_app_assoc]
  erw [reassoc_of% bc']
  have n1 := (smallEtalePullbackComp f' g).inv.naturality (can f A)
  have n2 := WeilConjectures.CurveTrace.Twist.pull_map_eqToHom h.w.symm (can f A)
  have n3 := (smallEtalePullbackComp g' f).hom.naturality (can f A)
  have n4 := congrArg (fun z => (smallEtalePullback g').map z) (can_counit f A)
  simp only [can, Functor.comp_map, Functor.id_map, CategoryTheory.Functor.map_comp, Category.assoc] at n1 n2 n3 n4 ⊢
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% n3, reassoc_of% n4, constIso_comp_hom g' f A,
    Iso.hom_inv_id_app_assoc, constIso_hom_eqToHom h.w.symm A, constIso_comp_hom f' g A]

end WeilConjectures.CurveTrace.ConstantBaseChange
end

end
