-- Prove2me | solution 1 for WeilConjectures.Etale.L2c.lerayOpenExchangeNatIso_cocycle_inner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:03.606258+00:00
-- url     : https://prove2.me/submissions/baa7d6e0-4c1c-4c18-8537-a703272e9b66

import Mathlib
import Definitions.hex_d0.hex_5d.Def_WeilConjectures_Etale_L2c_LerayOpenExchangeNatIsoCocycleInnerDefs
import Theorems.hex_82.hex_e0.Thm_WeilConjectures_Etale_L2r_dominatedInnerIso_restr_open
import Theorems.hex_55.hex_28.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_vcomp_app
import Theorems.hex_77.hex_70.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_inv_restr
import Theorems.hex_a1.hex_2a.Thm_WeilConjectures_Homological_eq_of_map_eq_of_isIso_unit

attribute [local instance] WeilConjectures.Etale.L2c.l2cShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.L2c.lerayOpenExchangeNatIso_cocycle_inner`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram openShriekUnitNatIso derivedPushOpenBaseChangeNatIso lerayOpenExchangeNatIso derivedPushCompositionNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale.L2c

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

private lemma lOR_hom_app {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (lOR jP r g jV H j).hom.app K =
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app ((pullPlus (shriek (j ≫ jP))).obj K) ≫
        (derivedPush r).map ((pullPlus (restr jP)).map ((pPSC j jP).hom.app K) ≫
          (openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj K)) := by
  simp [WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict]
  rfl

/-- Cocycle property of the open–proper exchange isomorphism along a proper dominating map -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X T P T' P' Q Y : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P) [IsOpenImmersion t]
    (s : T ⟶ Y) (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k : Y ⟶ Q) [IsOpenImmersion k]
    (H : IsPullback t s b k)
    (ρ : P' ⟶ P) [IsProper ρ] (hρ : LocallyProjective K ρ)
    (ρT : T' ⟶ T) [IsProper ρT] (hρT : LocallyProjective K ρT)
    (t' : T' ⟶ P') [IsOpenImmersion t'] (v' : X ⟶ T') [IsOpenImmersion v']
    (Ht : IsPullback t' ρT ρ t) (Hv : IsPullback v' (𝟙 X) ρT v)
    (Hvt : IsPullback (v' ≫ t') (𝟙 X) ρ (v ≫ t)) (Hc : IsPullback t' (ρT ≫ s) (ρ ≫ b) k)
    (hρb : LocallyProjective K (ρ ≫ b))
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (x : D) :
    (lerayOpenExchangeNatIso t' (ρT ≫ s) (ρ ≫ b) hρb k Hc v' E hE).inv.app x =
      (derivedPushCompositionNatIso ρ b).hom.app ((pullPlus (shriek (v' ≫ t'))).obj (E.obj x)) ≫
        (derivedPush b).map ((dominatedInnerIso (v ≫ t) ρ hρ (v' ≫ t') Hvt E hE).hom.app x) ≫
        (lerayOpenExchangeNatIso t s b hb k H v E hE).inv.app x ≫
        (pullPlus (shriek k)).map ((derivedPush s).map ((dominatedInnerIso v ρT hρT v' Hv E hE).inv.app x) ≫
          (derivedPushCompositionNatIso ρT s).inv.app ((pullPlus (shriek v')).obj (E.obj x))) := by
  haveI : IsIso (oSA k).unit := inferInstanceAs (IsIso (openShriekUnitNatIso k).hom)
  refine WeilConjectures.Homological.eq_of_map_eq_of_isIso_unit (oSA k)
    ((lerayOpenExchangeNatIso t' (ρT ≫ s) (ρ ≫ b) hρb k Hc v' E hE).app x).symm (Iso.refl _) ?_
  rw [lerayOpenExchangeNatIso_inv_restr]
  simp only [Functor.map_comp]
  rw [lerayOpenExchangeNatIso_inv_restr t s b hb k H v E hE x]
  have nu := (oSA k).unit.naturality ((derivedPush s).map ((dominatedInnerIso v ρT hρT v' Hv E hE).inv.app x) ≫
          (derivedPushCompositionNatIso ρT s).inv.app ((pullPlus (shriek v')).obj (E.obj x)))
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at nu
  simp only [Category.assoc]
  erw [← nu]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (oSA k).unit.app _) ?_
  simp only [Category.assoc, lOR_hom_app]
  have n := (derivedPushOpenBaseChangeNatIso t s b k H).hom.naturality
    ((dominatedInnerIso (v ≫ t) ρ hρ (v' ≫ t') Hvt E hE).hom.app x)
  simp only [Functor.comp_map] at n
  erw [reassoc_of% n]
  have hr := L2r.dominatedInnerIso_restr_open v t ρ hρ ρT hρT t' v' Ht Hv Hvt E hE x
  have hr' : (pullPlus (restr t)).map ((dominatedInnerIso (v ≫ t) ρ hρ (v' ≫ t') Hvt E hE).hom.app x) ≫
      ((pullPlus (restr t)).map ((pPSC v t).hom.app (E.obj x)) ≫
        (openShriekUnitNatIso t).inv.app ((pullPlus (shriek v)).obj (E.obj x))) ≫
      (dominatedInnerIso v ρT hρT v' Hv E hE).inv.app x =
      (lOR t' ρT ρ t Ht v').hom.app (E.obj x) := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ ((openShriekUnitNatIso t).inv.app _), hr,
      Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _
  have hr'' := congrArg (fun f ↦ (derivedPush s).map f) hr'
  simp only [Functor.map_comp] at hr''
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hr'']
  simp only [lOR_hom_app, Functor.map_comp, Category.assoc]
  have hv := derivedPushOpenBaseChangeNatIso_vcomp_app Ht H Hc
    ((pullPlus (shriek (v' ≫ t'))).obj (E.obj x))
  erw [reassoc_of% hv]
  have nd1 := (derivedPushCompositionNatIso ρT s).hom.naturality
    ((pullPlus (restr t')).map ((pPSC v' t').hom.app (E.obj x)))
  have nd2 := (derivedPushCompositionNatIso ρT s).hom.naturality
    ((openShriekUnitNatIso t').inv.app ((pullPlus (shriek v')).obj (E.obj x)))
  simp only [Functor.comp_map] at nd1 nd2
  erw [← reassoc_of% nd1, ← reassoc_of% nd2, Iso.hom_inv_id_app, Category.comp_id]

end WeilConjectures.Etale.L2c
end

end
