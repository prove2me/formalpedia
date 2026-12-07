-- Prove2me | solution 1 for WeilConjectures.Etale.L5ex.lerayOpenExchangeNatIso_inv_vcomp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:25:52.238277+00:00
-- url     : https://prove2.me/submissions/abe01432-4149-4214-b5d0-d9cf340c565c

import Mathlib
import Definitions.hex_4a.hex_ab.Def_WeilConjectures_Etale_L5ex_LerayOpenExchangeNatIsoInvVcompDefs
import Theorems.hex_6c.hex_24.Thm_WeilConjectures_Etale_L5r_lerayOpenExchangeNatIso_inv_restr_comp
import Theorems.hex_55.hex_28.Thm_WeilConjectures_Etale_derivedPushOpenBaseChangeNatIso_vcomp_app
import Theorems.hex_77.hex_70.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_inv_restr
import Theorems.hex_a1.hex_2a.Thm_WeilConjectures_Homological_eq_of_map_eq_of_isIso_unit

attribute [local instance] WeilConjectures.Etale.L5ex.l5exShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.L5ex.lerayOpenExchangeNatIso_inv_vcomp`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram openShriekUnitNatIso derivedPushOpenBaseChangeNatIso derivedPushCompositionNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale.L5ex

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

private lemma lOR_hom_app {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (lOR jP r g jV H j).hom.app L =
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app ((pullPlus (shriek (j ≫ jP))).obj L) ≫
        (derivedPush r).map ((pullPlus (restr jP)).map ((pPSC j jP).hom.app L) ≫
          (openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj L)) := by
  simp [WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict]
  rfl

private lemma lOR_vcomp {X A₁₂ T₁ A₂ T₂ Y M : Scheme.{0}} (j : X ⟶ A₁₂) [IsOpenImmersion j]
    (t₁₂ : A₁₂ ⟶ T₁) [IsOpenImmersion t₁₂] (π : A₁₂ ⟶ A₂) (β : T₁ ⟶ T₂) (t₂ : A₂ ⟶ T₂)
    [IsOpenImmersion t₂] (s₂ : A₂ ⟶ Y) (b : T₂ ⟶ M) (k : Y ⟶ M) [IsOpenImmersion k]
    (H₁₂ : IsPullback t₁₂ π β t₂) (H₂ : IsPullback t₂ s₂ b k) (Hv : IsPullback t₁₂ (π ≫ s₂) (β ≫ b) k)
    (L : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (restr k)).map ((derivedPushCompositionNatIso β b).hom.app
        ((pullPlus (shriek (j ≫ t₁₂))).obj L)) ≫
      (derivedPushOpenBaseChangeNatIso t₂ s₂ b k H₂).hom.app
        ((derivedPush β).obj ((pullPlus (shriek (j ≫ t₁₂))).obj L)) ≫
      (derivedPush s₂).map ((lOR t₁₂ π β t₂ H₁₂ j).hom.app L) ≫
      (derivedPushCompositionNatIso π s₂).inv.app ((pullPlus (shriek j)).obj L) =
    (lOR t₁₂ (π ≫ s₂) (β ≫ b) k Hv j).hom.app L := by
  rw [lOR_hom_app, lOR_hom_app]
  have n := (derivedPushCompositionNatIso π s₂).inv.naturality
    ((pullPlus (restr t₁₂)).map ((pPSC j t₁₂).hom.app L) ≫
      (openShriekUnitNatIso t₁₂).inv.app ((pullPlus (shriek j)).obj L))
  simp only [Functor.comp_map] at n
  have hv := derivedPushOpenBaseChangeNatIso_vcomp_app H₁₂ H₂ Hv ((pullPlus (shriek (j ≫ t₁₂))).obj L)
  rw [Functor.map_comp, Category.assoc]
  erw [n, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  simp only [Category.assoc]
  erw [reassoc_of% hv]
  simp

/-- Vertical pasting of the open–proper exchange isomorphism -/
theorem _root_.solution {𝕜 : Type} [Field 𝕜] [PerfectField 𝕜]
    {X A₁ A₁₂ T₁ Y₁ A₂ T₂ Y M : Scheme.{0}} (v₁ : X ⟶ A₁) [IsOpenImmersion v₁]
    (τ : A₁ ⟶ A₁₂) [IsOpenImmersion τ] (t₁₂ : A₁₂ ⟶ T₁) [IsOpenImmersion t₁₂] (s₁ : A₁ ⟶ Y₁)
    (π : A₁₂ ⟶ A₂) [IsProper π] (hπ : LocallyProjective 𝕜 π) (β : T₁ ⟶ T₂) [IsProper β]
    (hβ : LocallyProjective 𝕜 β) (v₂ : Y₁ ⟶ A₂) [IsOpenImmersion v₂] (t₂ : A₂ ⟶ T₂)
    [IsOpenImmersion t₂] (s₂ : A₂ ⟶ Y) (b : T₂ ⟶ M) [IsProper b] (hb : LocallyProjective 𝕜 b)
    (hβb : LocallyProjective 𝕜 (β ≫ b)) (k : Y ⟶ M) [IsOpenImmersion k]
    (H₁₂ : IsPullback t₁₂ π β t₂) (Hτ : IsPullback τ s₁ π v₂) (H₂ : IsPullback t₂ s₂ b k)
    (Hc : IsPullback (τ ≫ t₁₂) s₁ β (v₂ ≫ t₂)) (Hv : IsPullback t₁₂ (π ≫ s₂) (β ≫ b) k)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ lerayShriekAb v₁ s₁)) (x : D) :
    (lerayOpenExchangeNatIso t₁₂ (π ≫ s₂) (β ≫ b) hβb k Hv (v₁ ≫ τ) E hE).inv.app x =
      (derivedPushCompositionNatIso β b).hom.app ((pullPlus (shriek ((v₁ ≫ τ) ≫ t₁₂))).obj (E.obj x)) ≫
        (derivedPush b).map ((derivedPush β).map
          (eqToHom (by rw [pullPlus_shriek_congr (Category.assoc v₁ τ t₁₂)]; rfl))) ≫
        (derivedPush b).map ((lerayOpenExchangeNatIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ E hE).inv.app x) ≫
        (lerayOpenExchangeNatIso t₂ s₂ b hb k H₂ v₂ (E ⋙ lerayShriekAb v₁ s₁) hE').inv.app x ≫
        (pullPlus (shriek k)).map ((derivedPush s₂).map
          ((lerayOpenExchangeNatIso τ s₁ π hπ v₂ Hτ v₁ E hE).hom.app x)) ≫
        (pullPlus (shriek k)).map ((derivedPushCompositionNatIso π s₂).inv.app
          ((pullPlus (shriek (v₁ ≫ τ))).obj (E.obj x))) := by
  have : IsIso (oSA k).unit := inferInstanceAs (IsIso (openShriekUnitNatIso k).hom)
  refine WeilConjectures.Homological.eq_of_map_eq_of_isIso_unit (oSA k)
    (A := (lerayShriekAb (v₁ ≫ τ) (π ≫ s₂)).obj (E.obj x))
    (B := (lerayShriekAb (v₁ ≫ τ) (π ≫ s₂)).obj (E.obj x))
    ((lerayOpenExchangeNatIso t₁₂ (π ≫ s₂) (β ≫ b) hβb k Hv (v₁ ≫ τ) E hE).app x).symm
    (Iso.refl _) ?_
  have kb := lerayOpenExchangeNatIso_inv_restr t₁₂ (π ≫ s₂) (β ≫ b) hβb k Hv (v₁ ≫ τ) E hE x
  have k2 := lerayOpenExchangeNatIso_inv_restr t₂ s₂ b hb k H₂ v₂ (E ⋙ lerayShriekAb v₁ s₁) hE' x
  have r5 := L5r.lerayOpenExchangeNatIso_inv_restr_comp v₁ τ t₁₂ s₁ π hπ β hβ v₂ t₂ H₁₂ Hτ Hc E hE x
  have r5' := congrArg (fun f ↦ (derivedPush s₂).map f) r5
  simp only [Functor.map_comp] at r5'
  have unit_nat : ∀ {A B : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y)} (f : A ⟶ B),
      (oSA k).unit.app A ≫ (pullPlus (restr k)).map ((pullPlus (shriek k)).map f) =
        f ≫ (oSA k).unit.app B := fun f ↦ ((oSA k).unit.naturality f).symm
  have bc_nat : ∀ {A B : DerivedCategory.Plus (SmallEtaleAbelianSheaf T₂)} (f : A ⟶ B)
      {Z : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y)}
      (h : (derivedPush s₂).obj ((pullPlus (restr t₂)).obj B) ⟶ Z),
      (pullPlus (restr k)).map ((derivedPush b).map f) ≫
          (derivedPushOpenBaseChangeNatIso t₂ s₂ b k H₂).hom.app B ≫ h =
        (derivedPushOpenBaseChangeNatIso t₂ s₂ b k H₂).hom.app A ≫
          (derivedPush s₂).map ((pullPlus (restr t₂)).map f) ≫ h := by
    intro A B f Z h
    have := (derivedPushOpenBaseChangeNatIso t₂ s₂ b k H₂).hom.naturality f
    simp only [Functor.comp_map] at this
    rw [reassoc_of% this]
  have G : (lOR t₁₂ (π ≫ s₂) (β ≫ b) k Hv (v₁ ≫ τ)).hom.app (E.obj x) =
      (pullPlus (restr k)).map
        ((derivedPushCompositionNatIso β b).hom.app ((pullPlus (shriek ((v₁ ≫ τ) ≫ t₁₂))).obj (E.obj x))) ≫
      (pullPlus (restr k)).map ((derivedPush b).map ((derivedPush β).map
          (eqToHom (by rw [pullPlus_shriek_congr (Category.assoc v₁ τ t₁₂)]; rfl)))) ≫
      (pullPlus (restr k)).map
        ((derivedPush b).map ((lerayOpenExchangeNatIso (τ ≫ t₁₂) s₁ β hβ (v₂ ≫ t₂) Hc v₁ E hE).inv.app x)) ≫
      (lOR t₂ s₂ b k H₂ v₂).hom.app ((E ⋙ lerayShriekAb v₁ s₁).obj x) ≫
      (derivedPush s₂).map ((lerayOpenExchangeNatIso τ s₁ π hπ v₂ Hτ v₁ E hE).hom.app x) ≫
      (derivedPushCompositionNatIso π s₂).inv.app ((pullPlus (shriek (v₁ ≫ τ))).obj (E.obj x)) := by
    rw [lOR_hom_app t₂ s₂ b k H₂ v₂]
    simp only [Category.assoc]
    erw [bc_nat, bc_nat]
    simp only [Functor.map_comp, Category.assoc]
    erw [reassoc_of% r5']
    rw [← Functor.map_comp_assoc (derivedPush s₂) ((lerayOpenExchangeNatIso τ s₁ π hπ v₂ Hτ v₁ E hE).inv.app x),
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [eqToHom_map]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (lOR_vcomp (v₁ ≫ τ) t₁₂ π β t₂ s₂ b k H₁₂ H₂ Hv (E.obj x)).symm
  have T := (oSA k).unit.naturality
    ((derivedPush s₂).map ((lerayOpenExchangeNatIso τ s₁ π hπ v₂ Hτ v₁ E hE).hom.app x) ≫
      (derivedPushCompositionNatIso π s₂).inv.app ((pullPlus (shriek (v₁ ≫ τ))).obj (E.obj x)))
  simp only [Functor.id_map, Functor.comp_map, Functor.map_comp, Category.assoc] at T
  rw [kb, G]
  simp only [Functor.map_comp, Category.assoc]
  erw [k2, T]
  simp only [Category.assoc]
  rfl

end WeilConjectures.Etale.L5ex
end

end
