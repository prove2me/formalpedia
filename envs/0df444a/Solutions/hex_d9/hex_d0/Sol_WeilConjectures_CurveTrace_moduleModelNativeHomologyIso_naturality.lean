-- Prove2me | solution 1 for WeilConjectures.CurveTrace.moduleModelNativeHomologyIso_naturality
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:22.779621+00:00
-- url     : https://prove2.me/submissions/b69aea4e-dee3-41cc-a512-c5fff444514b

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_23.hex_eb.Def_WeilConjectures_CurveTrace_PerfectModuleDerivedHomologyNaturality
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_60.hex_7a.Def_WeilConjectures_CurveTrace_PerfectDerivedHomologyNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.moduleModelNativeHomologyIso_naturality`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb
variable {R : Type} [Ring R]
  {A : DerivedCategory Ab.{1}} (P : CochainComplex (ModuleCat.{1} R) ℤ)
  (i : A ≅ DerivedCategory.Q.obj
    (((forget₂ (ModuleCat.{1} R) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))

variable (d : End A) (φ : End P)
  (hs : d ≫ i.hom = i.hom ≫ DerivedCategory.Q.map
    (((forget₂ (ModuleCat.{1} R) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map φ))

include hs in
/-- Naturality of the homology of a module model -/
theorem _root_.solution (q : ℤ) :
    (forget₂ (ModuleCat.{1} R) Ab.{1}).map (homologyMap φ q) ≫
        (moduleModelNativeHomologyIso P i q).hom =
      (moduleModelNativeHomologyIso P i q).hom ≫
        (DerivedCategory.homologyFunctor Ab.{1} q).map d := by
  let V := forget₂ (ModuleCat.{1} R) Ab.{1}
  let VP := (V.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let k : (DerivedCategory.homologyFunctor Ab.{1} q).obj A ≅ VP.homology q :=
    (DerivedCategory.homologyFunctor Ab.{1} q).mapIso i ≪≫
      (DerivedCategory.homologyFunctorFactors Ab.{1} q).app VP
  have h := derivedHomologyMap_comparison i i d
    ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) hs q
  change (DerivedCategory.homologyFunctor Ab.{1} q).map d ≫ k.hom =
    k.hom ≫ homologyMap ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) q at h
  have hk : homologyMap ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) q ≫ k.inv =
      k.inv ≫ (DerivedCategory.homologyFunctor Ab.{1} q).map d := by
    have hh := congrArg (fun z => k.inv ≫ z ≫ k.inv) h
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using hh.symm
  have hv := ShortComplex.mapHomologyIso_inv_naturality ((HomologicalComplex.shortComplexFunctor _ _ q).map φ) V
  change V.map (homologyMap φ q) ≫ ((P.sc q).mapHomologyIso V).inv =
    ((P.sc q).mapHomologyIso V).inv ≫
      homologyMap ((V.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) q at hv
  change V.map (homologyMap φ q) ≫ ((P.sc q).mapHomologyIso V).inv ≫ k.inv = _
  rw [← Category.assoc, hv, Category.assoc, hk]
  rfl

end WeilConjectures.CurveTrace
end

end
