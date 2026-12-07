-- Prove2me | solution 1 for WeilConjectures.Homological.exactPlusSingle_homology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:11:07.738994+00:00
-- url     : https://prove2.me/submissions/f009d760-710f-4548-994e-b07be37e1c28

import Mathlib
import Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
import Theorems.hex_c5.hex_85.Thm_WeilConjectures_Homological_exactPlusHomologyNatIso_hom_app
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota
import Theorems.hex_37.hex_ea.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_homology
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
# Solution of `WeilConjectures.Homological.exactPlusSingle_homology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso)

namespace WeilConjectures.Homological

section ShortComplexSingle

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end ShortComplexSingle

section DerivedSingle

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]


end DerivedSingle

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

/-- The identifications $H^nF^+\cong FH^n$ and $H^nS_n\cong\mathrm{id}$ are compatible -/
theorem _root_.solution (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ]
    [PreservesFiniteColimits φ] (n : ℤ) (M : A) :
    (DerivedCategory.Plus.homologyFunctor B n).map ((exactPlusSingleNatIso φ n).hom.app M) ≫
        (sH n : _ ≅ 𝟭 B).hom.app (φ.obj M) =
      (exactPlusHomologyNatIso φ n).hom.app ((DerivedCategory.Plus.singleFunctor A n).obj M) ≫
        φ.map ((sH n : _ ≅ 𝟭 A).hom.app M) := by
  rw [exactPlusHomologyNatIso_hom_app]
  change (DerivedCategory.homologyFunctor B n).map
    (DerivedCategory.Plus.ι.map ((exactPlusSingleNatIso φ n).hom.app M)) ≫ _ = _
  rw [WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]
  simp only [WeilConjectures.PoincareDuality.TraceFK.singleHomology, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, DerivedCategory.Plus.singleFunctorιIso,
    Iso.refl_hom, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.id_comp]
  exact mapDerivedCategorySingleFunctor_homology φ n M

variable {D : Type*} [Category* D]

end Plus

end WeilConjectures.Homological
end

end
