-- Prove2me | solution 1 for WeilConjectures.Homological.exactDerivedAdjunction_commShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:16:23.053734+00:00
-- url     : https://prove2.me/submissions/9fc26116-33dc-43a0-831f-97e107f5c304

import Mathlib
import Theorems.hex_56.hex_60.Thm_WeilConjectures_Homological_natTransCommShift_of_whiskerLeft_localization
import Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactDerivedAdjunction_commShift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)

open private WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction from Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayOpenAdj

private instance shp6_cochainUnit {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] (a : F ⊣ G) :
    NatTrans.CommShift (WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction a).unit ℤ := ⟨fun n ↦ by
  ext K i
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, HomologicalComplex.comp_f,
    Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, CochainComplex.shiftFunctor_map_f',
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.id_f]
  erw [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm⟩

/-- The derived adjunction of exact adjoint functors is compatible with shifts -/
theorem _root_.solution {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] [HasDerivedCategory A] [HasDerivedCategory B]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : F ⊣ G) : (exactDerivedAdjunction a).CommShift ℤ := by
  refine Adjunction.CommShift.mk' _ _ ?_
  let QA : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  let QB : CochainComplex B ℤ ⥤ DerivedCategory B := DerivedCategory.Q
  let cu := (WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction a).unit
  have hw : Functor.whiskerLeft QA (exactDerivedAdjunction a).unit =
      (Functor.rightUnitor QA).hom ≫ (Functor.leftUnitor QA).inv ≫ Functor.whiskerRight cu QA ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (F.mapHomologicalComplex (.up ℤ)) G.mapDerivedCategoryFactors.inv ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight F.mapDerivedCategoryFactors.inv G.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom := by
    ext K
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    unfold exactDerivedAdjunction
    rw [Adjunction.localization_unit_app]
    erw [Category.id_comp]
    rfl
  have : NatTrans.CommShift (Functor.whiskerLeft QA (exactDerivedAdjunction a).unit) ℤ := by
    rw [hw]
    infer_instance
  exact natTransCommShift_of_whiskerLeft_localization QA (HomologicalComplex.quasiIso A (.up ℤ)) _

end WeilConjectures.Homological
end

end
