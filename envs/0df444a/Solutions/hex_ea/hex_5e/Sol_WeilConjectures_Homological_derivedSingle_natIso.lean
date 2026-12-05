-- Prove2me | solution 1 for WeilConjectures.Homological.derivedSingle_natIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:11.502765+00:00
-- url     : https://prove2.me/submissions/ac3246ec-076e-48a0-b3b5-929daa6b9fa5

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Theorems.hex_52.hex_bb.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_hom_app
import Theorems.hex_ae.hex_55.Thm_WeilConjectures_Homological_singleMapHomologicalComplex_nat
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.derivedSingle_natIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
namespace WeilConjectures.CurveTrace.FrameClass.DerivedLocal
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem derivedNatIso_Q (e : F ≅ G) (P : CochainComplex C ℤ) :
    (derivedNatIso e).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app P) ≫
          G.mapDerivedCategoryFactors.inv.app P := by
  let H := Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    (HomologicalComplex.quasiIso C (.up ℤ)) (DerivedCategory D)
  exact congrArg (fun t => t.app P) (H.map_preimage
    (F.mapDerivedCategoryFactors ≪≫
      Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q ≪≫
        G.mapDerivedCategoryFactors.symm).hom)

section Composite
variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

end Composite

end WeilConjectures.CurveTrace.FrameClass.DerivedLocal
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits


open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedNatIso_Q)

namespace WeilConjectures.Homological

section ShortComplexComp

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

end ShortComplexComp

section Cochain

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]


end Cochain

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Derived

section DerivedFun

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]


end DerivedFun

section Carre

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


end Carre

section Single

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

/-- Single complexes and the derived isomorphism induced by an isomorphism of exact functors -/
theorem _root_.solution {F G : A ⥤ B} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) (n : ℤ) (X : A) :
    (derivedNatIso e).hom.app ((DerivedCategory.singleFunctor A n).obj X) ≫
        (G.mapDerivedCategorySingleFunctor n).hom.app X =
      (F.mapDerivedCategorySingleFunctor n).hom.app X ≫
        (DerivedCategory.singleFunctor B n).map (e.hom.app X) := by
  rw [mapDerivedCategorySingleFunctor_hom_app, mapDerivedCategorySingleFunctor_hom_app]
  erw [derivedNatIso_Q e ((HomologicalComplex.single A (.up ℤ) n).obj X)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← DerivedCategory.Q.map_comp]
  erw [singleMapHomologicalComplex_nat e.hom n X]
  rw [DerivedCategory.Q.map_comp]
  rfl

end Single

section CarreSingle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  {F₁ : A ⥤ B} {F₂ : B ⥤ D} {F₃ : A ⥤ C} {F₄ : C ⥤ D}
  [F₁.Additive] [F₂.Additive] [F₃.Additive] [F₄.Additive]
  [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [PreservesFiniteLimits F₃] [PreservesFiniteColimits F₃]
  [PreservesFiniteLimits F₄] [PreservesFiniteColimits F₄]


end CarreSingle

end WeilConjectures.Homological
end

end
