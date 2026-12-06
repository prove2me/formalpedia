-- Prove2me | solution 1 for WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:48.81022+00:00
-- url     : https://prove2.me/submissions/bc53f0f6-607b-4f33-9341-4ddbdb364e86

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_81.hex_71.Def_WeilConjectures_CurveTrace_AcyclicComparisonMaps

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory

namespace WeilConjectures.CurveTrace.DerivedResolution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  {A : C} (K L : CochainComplex.Plus C)
  (s : singlePlus A ⟶ K) (t : singlePlus A ⟶ L) [QuasiIso s.hom] [QuasiIso t.hom]
  (φ : K ⟶ L) (hφ : s ≫ φ = t)

variable (F : C ⥤ D) [F.Additive]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj K))]
  [IsIso (F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L))]

include hφ in
/-- Comparison isomorphisms through two acyclic resolutions agree -/
theorem _root_.solution :
    (viaResolutionPlusIso K s F).hom ≫ DerivedCategory.Plus.Qh.map
        (F.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient C).map φ)) =
      (viaResolutionPlusIso L t F).hom := by
  let HK := (HomotopyCategory.Plus.quotient C).obj K
  let HL := (HomotopyCategory.Plus.quotient C).obj L
  let a := (HomotopyCategory.Plus.quotient C).map φ
  let uK := F.rightDerivedFunctorPlusUnit.app HK
  let uL := F.rightDerivedFunctorPlusUnit.app HL
  haveI : IsIso uK := by dsimp [uK, HK]; infer_instance
  haveI : IsIso uL := by dsimp [uL, HL]; infer_instance
  apply (cancel_mono uL).1
  change ((F.rightDerivedFunctorPlus.map (resolutionDerivedIso K s).hom ≫ inv uK) ≫
      DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map a)) ≫ uL =
    (F.rightDerivedFunctorPlus.map (resolutionDerivedIso L t).hom ≫ inv uL) ≫ uL
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [show DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map a) ≫ uL =
      uK ≫ F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map a) from
        F.rightDerivedFunctorPlusUnit.naturality a]
  rw [IsIso.inv_hom_id_assoc, ← Functor.map_comp, resolutionDerivedIso_compare K L s t φ hφ]

end WeilConjectures.CurveTrace.DerivedResolution
end

end
