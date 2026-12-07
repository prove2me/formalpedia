-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso_zero_homology_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:47:22.607157+00:00
-- url     : https://prove2.me/submissions/eb7c0808-18c5-4b0d-b808-157fef603017

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso_zero_homology_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.concentratedIso_homology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK
open private concentratedIso_homology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

set_option backward.isDefEq.respectTransparency.types false in

theorem concentratedDiagramIso_homology_fac_zero
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    [∀ x, (E.obj x).IsLE 0] [∀ x, (E.obj x).IsGE 0] (x : D) :
    let H := DerivedCategory.Plus.homologyFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0)
      (DerivedCategory.homologyFunctor A 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
    H.map ((concentratedDiagramIso E 0).hom.app x) ≫ c.hom.app (H.obj (E.obj x)) = 𝟙 _ := by
  exact concentratedIso_homology (E.obj x) 0

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
namespace WeilConjectures.PoincareDuality.TraceFK

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    [∀ x, (E.obj x).IsLE 0] [∀ x, (E.obj x).IsGE 0]

/-- The top truncation in degree zero on cohomology -/
theorem _root_.solution (x : D) :
    let T := DerivedCategory.Plus.TStructure.t (C := A)
    let H := DerivedCategory.Plus.homologyFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0)
      (DerivedCategory.homologyFunctor A 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
    H.map ((T.truncGEπ 0).app (E.obj x) ≫ (topTruncationNatIso E 0).hom.app x) ≫
      c.hom.app (H.obj (E.obj x)) = 𝟙 _ := by
  intro T H c
  let S := DerivedCategory.Plus.singleFunctor A 0
  let L := E ⋙ T.truncGE 0
  let η : E ⋙ H ⟶ L ⋙ H := Functor.whiskerRight
    ((Functor.rightUnitor E).inv ≫ Functor.whiskerLeft E (T.truncGEπ 0)) H
  letI (y : D) : IsIso (η.app y) := by
    simpa only [η, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Category.id_comp] using
      (inferInstance : IsIso (H.map ((T.truncGEπ 0).app (E.obj y))))
  letI : IsIso η := NatIso.isIso_of_isIso_app η
  letI (y : D) : (L.obj y).IsLE 0 :=
    inferInstanceAs (((T.truncGE 0).obj (E.obj y)).IsLE 0)
  letI (y : D) : (L.obj y).IsGE 0 :=
    inferInstanceAs (((T.truncGE 0).obj (E.obj y)).IsGE 0)
  let b := concentratedDiagramIso L 0
  have hb : H.map (b.hom.app x) ≫ c.hom.app (H.obj (L.obj x)) = 𝟙 _ :=
    concentratedDiagramIso_homology_fac_zero L x
  have hη : η.app x = H.map ((T.truncGEπ 0).app (E.obj x)) := by
    simp only [η, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Category.id_comp]
  have ht : (topTruncationNatIso E 0).hom.app x =
      b.hom.app x ≫ S.map ((asIso η).inv.app x) := by
    simp only [topTruncationNatIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id]
    rfl
  have hc : H.map (S.map ((asIso η).inv.app x)) ≫ c.hom.app (H.obj (E.obj x)) =
      c.hom.app (H.obj (L.obj x)) ≫ (asIso η).inv.app x :=
    c.hom.naturality ((asIso η).inv.app x)
  calc
    _ = H.map ((T.truncGEπ 0).app (E.obj x)) ≫ H.map (b.hom.app x) ≫
        H.map (S.map ((asIso η).inv.app x)) ≫ c.hom.app (H.obj (E.obj x)) := by
      rw [ht, H.map_comp, H.map_comp, Category.assoc, Category.assoc]
    _ = H.map ((T.truncGEπ 0).app (E.obj x)) ≫ H.map (b.hom.app x) ≫
        c.hom.app (H.obj (L.obj x)) ≫ (asIso η).inv.app x := by
      rw [hc]
      rfl
    _ = H.map ((T.truncGEπ 0).app (E.obj x)) ≫ (asIso η).inv.app x := by
      rw [reassoc_of% hb]
    _ = 𝟙 _ := by
      rw [← hη]
      exact (asIso η).hom_inv_id_app x

end WeilConjectures.PoincareDuality.TraceFK
end

end
