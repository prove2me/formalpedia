-- Prove2me | solution 1 for WeilConjectures.Homological.pullPlusIdentityNatIso_commShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:53.278257+00:00
-- url     : https://prove2.me/submissions/48bfe643-f9d5-4b6b-b8a5-a061adc1afe6

import Mathlib
import Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat
import Theorems.hex_56.hex_60.Thm_WeilConjectures_Homological_natTransCommShift_of_whiskerLeft_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.pullPlusIdentityNatIso_commShift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits


open private WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

private instance shp7_mapHCId (A : Type*) [Category* A] [Abelian A] :
    NatTrans.CommShift (Functor.mapHomologicalComplexIdIso A (ComplexShape.up ℤ)).hom ℤ := ⟨fun n ↦ by
  ext K i
  simp [Functor.mapHomologicalComplex_commShiftIso_hom_app_f, Functor.mapHomologicalComplexIdIso,
    CochainComplex.shiftFunctor_map_f']
  exact Category.id_comp _⟩

/-- The identification $(\mathrm{id})^+\cong\mathrm{id}$ commutes with shifts -/
theorem _root_.solution (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A] :
    NatTrans.CommShift (WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso A).hom ℤ := by
  let Q : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  let W := HomologicalComplex.quasiIso A (.up ℤ)
  let a : (𝟭 A).mapDerivedCategory ≅ 𝟭 (DerivedCategory A) :=
    (Localization.fullyFaithfulWhiskeringLeft Q W (DerivedCategory A)).preimageIso
      ((𝟭 A).mapDerivedCategoryFactors ≪≫
        Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso A (.up ℤ)) Q ≪≫
        Functor.leftUnitor Q ≪≫ (Functor.rightUnitor Q).symm)
  have ha : NatTrans.CommShift a.hom ℤ := by
    have hw : Functor.whiskerLeft Q a.hom =
        ((𝟭 A).mapDerivedCategoryFactors ≪≫
          Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso A (.up ℤ)) Q ≪≫
          Functor.leftUnitor Q ≪≫ (Functor.rightUnitor Q).symm).hom :=
      (Localization.fullyFaithfulWhiskeringLeft Q W (DerivedCategory A)).map_preimage _
    have : NatTrans.CommShift (Functor.whiskerLeft Q a.hom) ℤ := by
      rw [hw]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
      infer_instance
    exact natTransCommShift_of_whiskerLeft_localization Q W _
  let ι : DerivedCategory.Plus A ⥤ DerivedCategory A := DerivedCategory.Plus.ι
  have hw2 : Functor.whiskerRight (WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso A).hom ι =
      (Functor.isoWhiskerLeft ι a ≪≫ Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm).hom := by
    unfold WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso
    exact ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage _
  have hw3 : Functor.whiskerRight (WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso A).hom ι =
      (WeilConjectures.TraceFormula.Additivity.pullPlusιIso (𝟭 A)).hom ≫ Functor.whiskerLeft ι a.hom ≫
        (Functor.rightUnitor ι).hom ≫ (Functor.leftUnitor ι).inv := by
    rw [hw2]
    ext L
    simp [ObjectProperty.liftCompιIso]
    exact (Category.id_comp _).symm
  have : NatTrans.CommShift
      (Functor.whiskerRight (WeilConjectures.PoincareDuality.TraceFK.pullPlusIdentityNatIso A).hom ι) ℤ := by
    rw [hw3]
    infer_instance
  exact WeilConjectures.TraceFormula.Additivity.natTransCommShift_of_whiskerRight ι _

end WeilConjectures.Homological
end

end
