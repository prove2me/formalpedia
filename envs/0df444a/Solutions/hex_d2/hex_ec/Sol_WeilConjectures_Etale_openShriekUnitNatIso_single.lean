-- Prove2me | solution 1 for WeilConjectures.Etale.openShriekUnitNatIso_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T04:57:18.802605+00:00
-- url     : https://prove2.me/submissions/351c50f4-d1e8-4347-9d0a-a325b4322220

import Mathlib
import Definitions.hex_31.hex_53.Def_WeilConjectures_Etale_OpenShriekUnitNatIsoSingleDefs
import Theorems.hex_8c.hex_a3.Thm_WeilConjectures_Homological_exactDerivedAdjunction_unit_Q
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota
import Theorems.hex_52.hex_bb.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_hom_app
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

attribute [local instance] WeilConjectures.Etale.sq10c2ShriekFiniteLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openShriekUnitNatIso_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (openShriekUnitNatIso exactPlusSingleNatIso exactDerivedAdjunction)
open WeilConjectures.Homological (exactDerivedAdjunction_unit_Q mapDerivedCategorySingleFunctor_hom_app exactPlusSingleNatIso_hom_iota)
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma unit_iso_chase {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A}
    (a : L ⊣ R) {Y X : A} (e : Y ≅ X) {Z : B} (e' : Z ≅ L.obj X) {W : A}
    (e'' : W ≅ R.obj (L.obj X)) :
    a.unit.app Y ≫ R.map (L.map e.hom ≫ e'.inv) ≫ R.map e'.hom ≫ e''.inv = e.hom ≫ a.unit.app X ≫ e''.inv := by
  rw [← R.map_comp_assoc, Category.assoc, e'.inv_hom_id, Category.comp_id]
  exact (a.unit.naturality_assoc e.hom e''.inv).symm

section Abstrait

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

set_option backward.isDefEq.respectTransparency.types false in
private lemma unit_single (a : L ⊣ R) (n : ℤ) (X : A) :
    (exactDerivedAdjunction a).unit.app ((DerivedCategory.singleFunctor A n).obj X) ≫
        R.mapDerivedCategory.map ((L.mapDerivedCategorySingleFunctor n).hom.app X) ≫
        (R.mapDerivedCategorySingleFunctor n).hom.app (L.obj X) =
      (DerivedCategory.singleFunctor A n).map (a.unit.app X) := by
  let S := (HomologicalComplex.single A (ComplexShape.up ℤ) n).obj X
  have hu := exactDerivedAdjunction_unit_Q a S
  have hn := R.mapDerivedCategoryFactors.inv.naturality
    ((HomologicalComplex.singleMapHomologicalComplex L (ComplexShape.up ℤ) n).hom.app X)
  simp only [Functor.comp_map] at hn
  rw [mapDerivedCategorySingleFunctor_hom_app, mapDerivedCategorySingleFunctor_hom_app]
  change (exactDerivedAdjunction a).unit.app (DerivedCategory.Q.obj S) ≫
      R.mapDerivedCategory.map (L.mapDerivedCategoryFactors.hom.app S ≫ DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex L (ComplexShape.up ℤ) n).hom.app X)) ≫
      R.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single B (ComplexShape.up ℤ) n).obj (L.obj X)) ≫
      DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex R (ComplexShape.up ℤ) n).hom.app
        (L.obj X)) =
    DerivedCategory.Q.map ((HomologicalComplex.single A (ComplexShape.up ℤ) n).map (a.unit.app X))
  rw [hu]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc R.mapDerivedCategory (L.mapDerivedCategoryFactors.inv.app S),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [← reassoc_of% hn, Iso.inv_hom_id_app_assoc]
  rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
  congr 1
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Functor.mapHomologicalComplex_map_f]
  change a.unit.app _ ≫ _ = _
  exact unit_iso_chase a _ _ _

end Abstrait

set_option backward.isDefEq.respectTransparency.types false in

/-- The derived unit of $j_!\dashv j^*$ on a single complex -/
theorem _root_.solution {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    (G : SmallEtaleAbelianSheaf X) (n : ℤ) :
    (openShriekUnitNatIso j).hom.app ((DerivedCategory.Plus.singleFunctor _ n).obj G) ≫
        (pullPlus (restr j)).map ((exactPlusSingleNatIso (shriek j) n).hom.app G) ≫
        (exactPlusSingleNatIso (restr j) n).hom.app ((shriek j).obj G) =
      (DerivedCategory.Plus.singleFunctor _ n).map ((shriekAdj j).unit.app G) := by
  apply DerivedCategory.Plus.ι.map_injective
  have hη : DerivedCategory.Plus.ι.map ((openShriekUnitNatIso j).hom.app
      ((DerivedCategory.Plus.singleFunctor _ n).obj G)) =
      (exactDerivedAdjunction (shriekAdj j)).unit.app
        (DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor _ n).obj G)) := by
    change DerivedCategory.Plus.ι.map
      ((WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).unit.app _) = _
    unfold WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    change _ ≫ (restr j).mapDerivedCategory.map (𝟙 _) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have hp : DerivedCategory.Plus.ι.map ((pullPlus (restr j)).map
      ((exactPlusSingleNatIso (shriek j) n).hom.app G)) =
      (restr j).mapDerivedCategory.map (DerivedCategory.Plus.ι.map
        ((exactPlusSingleNatIso (shriek j) n).hom.app G)) := rfl
  rw [Functor.map_comp, Functor.map_comp, hη, hp, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]
  exact unit_single (shriekAdj j) n G

end WeilConjectures.Etale
end

end
