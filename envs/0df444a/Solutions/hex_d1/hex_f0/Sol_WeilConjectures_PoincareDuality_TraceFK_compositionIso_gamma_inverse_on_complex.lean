-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.compositionIso_gamma_inverse_on_complex
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:13.467911+00:00
-- url     : https://prove2.me/submissions/1deeadf3-a3db-4ead-9240-49afa977eb32

import Mathlib
import Definitions.hex_de.hex_c1.Def_WeilConjectures_TraceFormula_AdditivityLinkTheta
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.compositionIso_gamma_inverse_on_complex`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
  [F.PreservesInjectiveObjects]

theorem compositionHomotopy_hom_on_complex (L : CochainComplex.Plus A) :
    let K := (HomotopyCategory.Plus.quotient A).obj L
    let c := (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
      (ComplexShape.up ℤ)).app L.obj
    let cPlus : G.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj L) ≅
        (F ⋙ G).mapCochainComplexPlus.obj L := ObjectProperty.isoMk _ c
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app K =
      (HomotopyCategory.Plus.quotient C).map cPlus.hom := by
  intro K c cPlus
  ext : 1
  change (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map c.hom =
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map c.hom
  rfl

variable (H : A ⥤ C) [H.Additive]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Additivity

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
    [EnoughInjectives A] [EnoughInjectives B]
    (P : A ⥤ B) (G : B ⥤ D) (H : A ⥤ D)
    [P.Additive] [G.Additive] [H.Additive] [P.PreservesInjectiveObjects]

/-- The composite derived isomorphism on complexes -/
theorem _root_.solution
    (e : P ⋙ G ≅ H) (L : CochainComplex.Plus A) :
    DerivedCategory.Plus.Q.map
        (ObjectProperty.homMk
          (X := (P ⋙ G).mapCochainComplexPlus.obj L)
          (Y := H.mapCochainComplexPlus.obj L)
          ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app L.obj)) ≫
        DerivedCategory.Plus.Q.map (gammaPlus P e.inv L) =
      DerivedCategory.Plus.Qh.map
        ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ G))).inv.app
          ((HomotopyCategory.Plus.quotient A).obj L)) := by
  let J := (HomotopyCategory.Plus.quotient A).obj L
  let c := (Functor.mapHomologicalComplexCompIso (Iso.refl (P ⋙ G))
    (ComplexShape.up ℤ)).app L.obj
  let cPlus : G.mapCochainComplexPlus.obj (P.mapCochainComplexPlus.obj L) ≅
      (P ⋙ G).mapCochainComplexPlus.obj L := ObjectProperty.isoMk _ c
  let α : (P ⋙ G).mapCochainComplexPlus.obj L ⟶ H.mapCochainComplexPlus.obj L :=
    ObjectProperty.homMk
      ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.up ℤ)).app L.obj)
  have hfactor : α ≫ gammaPlus P e.inv L ≫ cPlus.hom = 𝟙 _ := by
    ext1
    refine HomologicalComplex.hom_ext _ _ (fun q => ?_)
    change e.hom.app (L.obj.X q) ≫ e.inv.app (L.obj.X q) ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, e.hom_inv_id_app]
  let j := DerivedCategory.Plus.Qh.mapIso
    ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ G))).app J)
  have hhom : j.hom = DerivedCategory.Plus.Q.map cPlus.hom :=
    congrArg (fun f => DerivedCategory.Plus.Qh.map f)
      (compositionHomotopy_hom_on_complex P G L)
  change DerivedCategory.Plus.Q.map α ≫
    DerivedCategory.Plus.Q.map (gammaPlus P e.inv L) = j.inv

  apply (cancel_mono j.hom).1
  rw [j.inv_hom_id, hhom]
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    hfactor, CategoryTheory.Functor.map_id]
  rfl

end WeilConjectures.PoincareDuality.TraceFK
end

end
