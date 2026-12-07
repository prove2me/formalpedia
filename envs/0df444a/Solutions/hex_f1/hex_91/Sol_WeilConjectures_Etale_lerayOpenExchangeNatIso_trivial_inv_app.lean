-- Prove2me | solution 1 for WeilConjectures.Etale.lerayOpenExchangeNatIso_trivial_inv_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:15.452971+00:00
-- url     : https://prove2.me/submissions/451fa28b-ecd1-4ef8-b010-97149f476cdc

import Mathlib
import Definitions.hex_be.hex_8a.Def_WeilConjectures_Etale_LerayOpenExchangeNatIsoTrivialInvAppDefs
import Theorems.hex_93.hex_4a.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_hom_eq
import Theorems.hex_77.hex_70.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_inv_restr
import Theorems.hex_64.hex_7a.Thm_WeilConjectures_Etale_lerayOpenRestrict_hom_app
import Theorems.hex_17.hex_7a.Thm_WeilConjectures_Etale_restrBaseChange_id

attribute [local instance] WeilConjectures.Etale.r2cxShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayOpenExchangeNatIso_trivial_inv_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- The open–proper exchange isomorphism for the trivial cartesian square -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y Q : Scheme.{0}}
    (k : Y ⟶ Q) [IsOpenImmersion k] (hb : LocallyProjective K (𝟙 Q)) (H : IsPullback k (𝟙 Y) (𝟙 Q) k)
    (ι : X ⟶ Y) [IsOpenImmersion ι] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) (x : D) :
    (lerayOpenExchangeNatIso k (𝟙 Y) (𝟙 Q) hb k H ι E hE).inv.app x =
      (pushIdPlus Q).hom.app ((pullPlus (shriek (ι ≫ k))).obj (E.obj x)) ≫ (pPSC ι k).hom.app (E.obj x) ≫
        (pullPlus (shriek k)).map ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj (E.obj x))) := by
  have hinj : ∀ {A' A N : DerivedCategory.Plus (SmallEtaleAbelianSheaf Q)} {A'' N'}
      (_ : A' = (pullPlus (shriek k)).obj A'') (_ : N = (pullPlus (shriek k)).obj N') (φ : A' ≅ A)
      (f g : A ⟶ N), (pullPlus (restr k)).map f = (pullPlus (restr k)).map g → f = g := by
    intro A' A N A'' N' hA hN φ f g h
    subst hA hN
    refine (cancel_epi φ.hom).1 (((oSA k).homEquiv _ _).injective ?_)
    simp only [Adjunction.homEquiv_unit, Functor.map_comp, h]
  refine hinj (A := (E ⋙ lerayShriekAb (ι ≫ k) (𝟙 Q)).obj x)
    (N := (E ⋙ lerayShriekAb ι (𝟙 Y) ⋙ pullPlus (shriek k)).obj x) rfl rfl
    (((pPSC ι k).app (E.obj x)).symm ≪≫
      ((pushIdPlus Q).app ((pullPlus (shriek (ι ≫ k))).obj (E.obj x))).symm) _ _ ?_
  rw [lerayOpenExchangeNatIso_inv_restr, lerayOpenRestrict_hom_app,
    derivedPushOpenBaseChangeNatIso_hom_eq]
  have hb' : ∀ T, (restrBaseChange H.w).app T =
      (pullPlus (restr k)).map ((pushIdPlus Q).hom.app T) ≫
        (pushIdPlus Y).inv.app ((pullPlus (restr k)).obj T) := by
    intro T
    rw [← restrBaseChange_id k H.w T, Category.assoc]
    erw [Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [hb']
  simp only [Category.assoc, Functor.map_comp]
  have n1 := (pushIdPlus Y).inv.naturality ((pullPlus (restr k)).map ((pPSC ι k).hom.app (E.obj x)))
  have n2 := (pushIdPlus Y).inv.naturality
    ((WeilConjectures.PoincareDuality.TraceFK.openShriekUnitNatIso k).inv.app
      ((pullPlus (shriek ι)).obj (E.obj x)))
  have n3 := (oSA k).unit.naturality ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj (E.obj x)))
  simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at n1 n2 n3
  rw [← reassoc_of% n1, ← reassoc_of% n2]
  erw [n3]
  have hu : (WeilConjectures.PoincareDuality.TraceFK.openShriekUnitNatIso k).inv.app
      ((pullPlus (shriek ι)).obj (E.obj x)) ≫ (oSA k).unit.app ((pullPlus (shriek ι)).obj (E.obj x)) = 𝟙 _ :=
    (WeilConjectures.PoincareDuality.TraceFK.openShriekUnitNatIso k).inv_hom_id_app _
  rw [reassoc_of% hu]

end WeilConjectures.Etale
end

end
