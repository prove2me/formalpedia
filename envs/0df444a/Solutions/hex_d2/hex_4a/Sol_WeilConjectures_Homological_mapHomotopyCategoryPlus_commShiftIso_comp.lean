-- Prove2me | solution 1 for WeilConjectures.Homological.mapHomotopyCategoryPlus_commShiftIso_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:48.67215+00:00
-- url     : https://prove2.me/submissions/2f0b3be2-761a-4b6f-93ce-6cab74060208

import Mathlib
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull
import Theorems.hex_55.hex_5a.Thm_WeilConjectures_Homological_mapHomotopyCategory_commShiftIso_comp
import Theorems.hex_af.hex_d4.Thm_WeilConjectures_Homological_mapHomotopyCategory_comp_map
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
# Solution of `WeilConjectures.Homological.mapHomotopyCategoryPlus_commShiftIso_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits


namespace WeilConjectures.Homological

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

/-- Commutation with shifts of a composite on $K^+$ -/
theorem _root_.solution (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (a : ℤ) (K : HomotopyCategory.Plus A) :
    L.mapHomotopyCategoryPlus.map ((P.mapHomotopyCategoryPlus.commShiftIso a).hom.app K) ≫
        (L.mapHomotopyCategoryPlus.commShiftIso a).hom.app (P.mapHomotopyCategoryPlus.obj K) =
      ((P ⋙ L).mapHomotopyCategoryPlus.commShiftIso a).hom.app K := by
  apply (HomotopyCategory.Plus.ι D).map_injective
  have eP := NatTrans.shift_app_comm (WeilConjectures.TraceFormula.Additivity.mapHCPιIso P).hom a K
  have eL := NatTrans.shift_app_comm (WeilConjectures.TraceFormula.Additivity.mapHCPιIso L).hom a
    (P.mapHomotopyCategoryPlus.obj K)
  have eG := NatTrans.shift_app_comm (WeilConjectures.TraceFormula.Additivity.mapHCPιIso (P ⋙ L)).hom a K
  simp only [Functor.commShiftIso_comp_hom_app, ObjectProperty.liftCompιIso, Iso.refl_hom] at eP eL eG
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at eP eL eG
  rw [← cancel_mono (((HomotopyCategory.Plus.ι D).commShiftIso a).hom.app
    ((P ⋙ L).mapHomotopyCategoryPlus.obj K)), Functor.map_comp, Category.assoc]
  erw [eL, eG]
  change (L.mapHomotopyCategory _).map ((HomotopyCategory.Plus.ι C).map
    ((P.mapHomotopyCategoryPlus.commShiftIso a).hom.app K)) ≫ _ = _
  rw [← Functor.map_comp_assoc]
  erw [eP]
  rw [Functor.map_comp, Category.assoc, mapHomotopyCategory_comp_map]
  erw [mapHomotopyCategory_commShiftIso_comp]

variable [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]

end WeilConjectures.Homological
end

end
