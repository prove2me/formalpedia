-- Prove2me | solution 1 for WeilConjectures.Homological.topKappa_homology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:27:01.68925+00:00
-- url     : https://prove2.me/submissions/f3e4a3be-f8ef-40be-b412-f379bd217cfc

import Mathlib
import Theorems.hex_92.hex_b3.Thm_WeilConjectures_Homological_topTruncationNatIso_hom_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.topKappa_homology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology WeilConjectures.PoincareDuality.TraceFK.concentratedIso_homology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open WeilConjectures.PoincareDuality.TraceFK (topTruncationNatIso)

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
local notation "cIH" => WeilConjectures.PoincareDuality.TraceFK.concentratedIso_homology

variable {D : Type*} [Category* D]

/-- The top truncation induces the identity on $H^e$ -/
theorem _root_.solution (L : D ⥤ DerivedCategory.Plus A) (e : ℤ) [∀ x, (L.obj x).IsLE e] (x : D) :
    (DerivedCategory.Plus.homologyFunctor A e).map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L.obj x) ≫
          (topTruncationNatIso L e).hom.app x) ≫
      (sH e : _ ≅ 𝟭 A).hom.app ((DerivedCategory.Plus.homologyFunctor A e).obj (L.obj x)) = 𝟙 _ := by
  let T := DerivedCategory.Plus.TStructure.t (C := A)
  let H := DerivedCategory.Plus.homologyFunctor A e
  have := WeilConjectures.Homological.isIso_homology_truncGEpi (L.obj x) e
  have : ((T.truncGE e).obj (L.obj x)).IsLE e := inferInstanceAs (((T.truncGE e).obj (L.obj x)).IsLE e)
  have : ((T.truncGE e).obj (L.obj x)).IsGE e := inferInstanceAs (((T.truncGE e).obj (L.obj x)).IsGE e)
  rw [topTruncationNatIso_hom_app]
  have nat := (sH e : _ ≅ 𝟭 A).hom.naturality (inv (H.map ((T.truncGEπ e).app (L.obj x))))
  simp only [Functor.comp_map, Functor.id_map] at nat
  simp only [Functor.map_comp, Category.assoc]
  erw [nat, reassoc_of% (cIH ((T.truncGE e).obj (L.obj x)) e)]
  exact IsIso.hom_inv_id _

end Plus

end WeilConjectures.Homological
end

end
