-- Prove2me | solution 1 for WeilConjectures.Homological.cochainHomologyNatIso_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:34.578951+00:00
-- url     : https://prove2.me/submissions/32a38378-262c-4566-85c1-cf63942cd330

import Mathlib
import Theorems.hex_94.hex_be.Thm_WeilConjectures_Homological_cochainHomologyNatIso_hom_app
import Theorems.hex_bb.hex_ef.Thm_WeilConjectures_Homological_homologypi_mapHomologyIso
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
# Solution of `WeilConjectures.Homological.cochainHomologyNatIso_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat


namespace WeilConjectures.Homological

section ShortComplexSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

/-- The identification $H^nF\cong FH^n$ on a single complex -/
theorem _root_.solution (n : ℤ) (X : C) :
    (cHN F n).hom.app ((HomologicalComplex.single C (.up ℤ) n).obj X) ≫
        F.map (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n X).hom =
      (HomologicalComplex.homologyFunctor D _ n).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).hom.app X) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n (F.obj X)).hom := by
  rw [cochainHomologyNatIso_hom_app]
  refine (cancel_epi (((HomologicalComplex.single C (.up ℤ) n).obj X).sc n |>.map F).homologyπ).1 ?_
  erw [homologypi_mapHomologyIso_assoc]
  rw [← F.map_comp]
  erw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  have r : ((F.mapHomologicalComplex _).obj ((HomologicalComplex.single C (.up ℤ) n).obj X)).homologyπ n ≫
      HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).hom.app X) n ≫
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n (F.obj X)).hom =
      ((F.mapHomologicalComplex _).obj ((HomologicalComplex.single C (.up ℤ) n).obj X)).iCycles n ≫
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).hom.app X).f n ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) n (F.obj X)).hom := by
    rw [HomologicalComplex.homologyπ_naturality_assoc]
    erw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
      HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.cyclesMap_i_assoc]
  refine Eq.trans ?_ r.symm
  erw [HomologicalComplex.singleObjCyclesSelfIso_hom]
  rw [F.map_comp]
  erw [ShortComplex.mapCyclesIso_hom_iCycles_assoc]
  simp
  rfl

end ShortComplexSingle

section DerivedSingle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]


end DerivedSingle

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


variable {D : Type*} [Category* D]

end Plus

end WeilConjectures.Homological
end

end
