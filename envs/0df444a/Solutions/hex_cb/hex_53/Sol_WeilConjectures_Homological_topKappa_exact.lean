-- Prove2me | solution 1 for WeilConjectures.Homological.topKappa_exact
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T23:13:25.391288+00:00
-- url     : https://prove2.me/submissions/83964ec0-9730-4094-837b-5c0083beea8d

import Mathlib
import Theorems.hex_c3.hex_2c.Thm_WeilConjectures_Homological_exactPlusSingle_homology
import Theorems.hex_0d.hex_60.Thm_WeilConjectures_Homological_homology_injective_isLE
import Theorems.hex_f8.hex_37.Thm_WeilConjectures_Homological_pullPlus_isLE
import Theorems.hex_ce.hex_79.Thm_WeilConjectures_Homological_topKappa_homology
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
# Solution of `WeilConjectures.Homological.topKappa_exact`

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
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso topTruncationNatIso)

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

variable {D : Type*} [Category* D]

omit [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] in
private lemma chainK (φ : A ⥤ B) {P Q R U : B} {X Y : A} (Hf : P ⟶ Q) (Hp : Q ⟶ R) (Hs : R ⟶ U)
    (s1 : U ⟶ P) (s2 : R ⟶ φ.obj X) (q : φ.obj X ⟶ P) (r : Q ⟶ φ.obj Y) (s3 : Y ⟶ X)
    (r0 : P ⟶ φ.obj X) (Hk : X ⟶ Y) (hn : Hs ≫ s1 = s2 ≫ q) (hs : Hp ≫ s2 = r ≫ φ.map s3)
    (hr : Hf ≫ r = r0 ≫ φ.map Hk) (hk : Hk ≫ s3 = 𝟙 X) (hq : r0 ≫ q = 𝟙 P) :
    (Hf ≫ Hp ≫ Hs) ≫ s1 = 𝟙 P := by
  rw [Category.assoc, Category.assoc, hn, reassoc_of% hs, reassoc_of% hr, ← φ.map_comp_assoc, hk,
    CategoryTheory.Functor.map_id, Category.id_comp, hq]

/-- The top truncation commutes with an exact functor -/
theorem _root_.solution (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
    (L : D ⥤ DerivedCategory.Plus A) (e : ℤ) [∀ x, (L.obj x).IsLE e]
    [∀ x, ((L ⋙ pullPlus φ).obj x).IsLE e] (x : D) :
    (pullPlus φ).map ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L.obj x) ≫
          (topTruncationNatIso L e).hom.app x) ≫
        (exactPlusSingleNatIso φ e).hom.app
          ((DerivedCategory.Plus.homologyFunctor A e).obj (L.obj x)) ≫
        (DerivedCategory.Plus.singleFunctor B e).map ((exactPlusHomologyNatIso φ e).inv.app (L.obj x)) =
      (DerivedCategory.Plus.TStructure.t.truncGEπ e).app ((L ⋙ pullPlus φ).obj x) ≫
        (topTruncationNatIso (L ⋙ pullPlus φ) e).hom.app x := by
  have : ((pullPlus φ).obj ((𝟭 (DerivedCategory.Plus A)).obj (L.obj x))).IsLE e :=
    pullPlus_isLE φ (L.obj x) e
  apply homology_injective_isLE e
  refine (cancel_mono ((sH e : _ ≅ 𝟭 B).hom.app
    ((DerivedCategory.Plus.homologyFunctor B e).obj ((L ⋙ pullPlus φ).obj x)))).1 ?_
  refine Eq.trans ?_ (topKappa_homology (L ⋙ pullPlus φ) e x).symm
  have hn := (sH e : _ ≅ 𝟭 B).hom.naturality ((exactPlusHomologyNatIso φ e).inv.app (L.obj x))
  simp only [Functor.comp_map, Functor.id_map] at hn
  have hr := (exactPlusHomologyNatIso φ e).hom.naturality
    ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app (L.obj x) ≫ (topTruncationNatIso L e).hom.app x)
  simp only [Functor.comp_map] at hr
  rw [Functor.map_comp (DerivedCategory.Plus.homologyFunctor B e) ((pullPlus φ).map _),
    Functor.map_comp (DerivedCategory.Plus.homologyFunctor B e) ((exactPlusSingleNatIso φ e).hom.app _)]
  exact chainK φ _ _ _ _ _ _ _ _ _ _ hn (exactPlusSingle_homology φ e _) hr
    (topKappa_homology L e x) (Iso.hom_inv_id_app (exactPlusHomologyNatIso φ e) (L.obj x))

end Plus

end WeilConjectures.Homological
end

end
