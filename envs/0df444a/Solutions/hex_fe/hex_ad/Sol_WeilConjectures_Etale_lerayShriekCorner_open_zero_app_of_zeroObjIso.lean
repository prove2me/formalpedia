-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_open_zero_app_of_zeroObjIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T05:46:27.622518+00:00
-- url     : https://prove2.me/submissions/692dabb2-2a8c-4c25-86d7-bfe9698dc771

import Mathlib
import Theorems.hex_58.hex_35.Thm_WeilConjectures_Etale_cTr_lerayProjectiveCompositionNatIso_corner
import Theorems.hex_2d.hex_a1.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_left
import Theorems.hex_3e.hex_4c.Thm_WeilConjectures_Etale_lerayDominatedNatIso_id
import Theorems.hex_f1.hex_91.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_trivial_inv_app
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app
import Theorems.hex_40.hex_b2.Thm_WeilConjectures_Etale_lerayShriekCorner_open_zero_tail_of_zeroObjIso
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app
import Theorems.hex_7b.hex_49.Thm_WeilConjectures_Etale_r2c_top_of_objIso
import Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.r2cMainShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_open_zero_app_of_zeroObjIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem r2c_objIso_hom {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n : ℕ)
    (A : SmallEtaleAbelianSheaf U) : (rfShriekObjIso j p n A).hom = 𝟙 _ := rfl

private theorem r2c_zeroObjIso_inv {X Y : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι]
    (B : SmallEtaleAbelianSheaf X) : (rfShriekZeroObjIso ι B).inv = 𝟙 _ := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem r2c_tail_of_objIso {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) (n : ℕ) :
    (shriekHigherNatIso (ι ≫ k) q n).inv.app (G.obj x) ≫
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((derivedPush q).map ((pPSC ι k).hom.app ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))) ≫
        (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
            ((derivedPush q).map
              ((pullPlus (shriek k)).map
                ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))))) ≫
          (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
              ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
            (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                ((derivedPush q).map
                  ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
                    (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
                      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
              (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                  ((exactPlusSingleNatIso (shriek k) 0).inv.app
                    ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((r2cF₂ ι G).obj x))) ≫
                (derivedShriekHigher k q (n : ℤ)).map
                    ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q (n : ℤ)).map
                      ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
                        ((shriek ι).obj (G.obj x))) ≫
                    (shriekHigherNatIso k q n).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) =
    (higherDirectImage q n).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
      (RfShriek.higher k q n).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x))) := by
  have h := lerayShriekCorner_open_zero_tail_of_zeroObjIso ι k q G x n
  rw [r2c_objIso_hom, r2c_zeroObjIso_inv, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
    Category.comp_id] at h
  exact h

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem r2c_fin {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) :
    (shriekHigherNatIso (ι ≫ k) q (2 * (0 + 0))).inv.app (G.obj x) ≫
      (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map
          ((derivedPush q).map ((pPSC ι k).hom.app ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))) ≫
        (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map
            ((derivedPush q).map
              ((pullPlus (shriek k)).map
                ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))))) ≫
          (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map
              ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
            (Hp (SmallEtaleAbelianSheaf S) (((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map
                ((derivedPush q).map
                  ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
                    (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
                      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
              (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((0 : ℕ) : ℤ))).map
                  ((exactPlusSingleNatIso (shriek k) 0).inv.app
                    ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((r2cF₂ ι G).obj x))) ≫
                (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map
                    ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q ((2 * 0 : ℕ) : ℤ)).map
                      ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
                        ((shriek ι).obj (G.obj x))) ≫
                    (shriekHigherNatIso k q (2 * 0)).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) =
    (higherDirectImage q (2 * (0 + 0))).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
      (RfShriek.higher k q (2 * 0)).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x))) := by
  exact r2c_tail_of_objIso ι k q G x 0
set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- The degree-zero Leray corner when the first step is an open immersion with identity compactification -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S Q : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (ι : X ⟶ Y) [IsOpenImmersion ι]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hq : LocallyProjective K q) (hr : LocallyProjective K (𝟙 Y))
    (h : (ι ≫ k) ≫ q = ((ι ≫ 𝟙 Y) ≫ k) ≫ q) (ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) :
    (lerayShriekCorner w (ι ≫ k) q k q ι (𝟙 Y) hq hq hr h 0 0 ℓ hd hS G hG ht).hom.app x =
      (rfShriekObjIso (ι ≫ k) q (2 * (0 + 0)) (G.obj x)).hom ≫ (higherDirectImage q (2 * (0 + 0))).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
        (RfShriek.higher k q (2 * 0)).map ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x))) ≫
        (RfShriek.higher k q (2 * 0)).map (rfShriekZeroObjIso ι (G.obj x)).inv := by
  rw [show (rfShriekObjIso (ι ≫ k) q (2 * (0 + 0)) (G.obj x)).hom = 𝟙 _ from rfl, Category.id_comp,
    show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.comp_id]
  have hQ : LocallyProjective K (𝟙 Q) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K (q ≫ w) (𝟙 Q)
  have : QuasiCompact ι := inferInstance
  have Hu : IsPullback (ι ≫ k) (𝟙 X) (𝟙 Q) (ι ≫ k) := IsPullback.of_vert_isIso ⟨by simp⟩
  have Ht : IsPullback k (𝟙 Y) (𝟙 Q) k := IsPullback.of_vert_isIso ⟨by simp⟩
  rw [lerayShriekCorner_app, lerayProjectiveEdgeNatIso_app,
    cTr.lerayProjectiveCompositionNatIso_corner w (ι ≫ k) q k q ι (𝟙 Y) hq hq hr h (ι ≫ k) (𝟙 Q) (𝟙 Q)
      (by simp) (by simp) (by simp) Hu hQ hQ k Ht rfl,
    lerayDominatedNatIso_id]
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, Functor.map_comp, Category.assoc]
  rw [lerayThroughOpenIso_hom_app, lerayOpenExchangeNatIso_trivial_inv_app]
  have hg := congrArg (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))).map
    (derivedPushCompositionNatIso_id_left q ((pullPlus (shriek (ι ≫ k))).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))
  rw [Functor.map_comp] at hg
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hg]
  simp only [eqToIso.inv, Iso.symm_hom, eqToHom_app, eqToHom_map, eqToHom_trans_assoc, Category.assoc]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  haveI : ∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y)).obj x).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => inferInstanceAs (((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)).IsLE _)
  rw [WeilConjectures.Etale.r2c_top_of_objIso ι k q hq ℓ hd hS G ht x]
  erw [eqToHom_refl, Category.id_comp]
  rw [show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.id_comp]
  exact r2c_fin ι k q G x

end WeilConjectures.Etale
end

end
