-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_open_app_of_zeroObjIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T05:46:26.342203+00:00
-- url     : https://prove2.me/submissions/77d5da85-9388-4eea-896b-723324213401

import Mathlib
import Definitions.hex_a5.hex_36.Def_WeilConjectures_Etale_LerayShriekCornerOpenAppDefs
import Theorems.hex_58.hex_35.Thm_WeilConjectures_Etale_cTr_lerayProjectiveCompositionNatIso_corner
import Theorems.hex_2d.hex_a1.Thm_WeilConjectures_Etale_derivedPushCompositionNatIso_id_left
import Theorems.hex_3e.hex_4c.Thm_WeilConjectures_Etale_lerayDominatedNatIso_id
import Theorems.hex_f1.hex_91.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_trivial_inv_app
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app
import Theorems.hex_91.hex_5b.Thm_WeilConjectures_Etale_lerayShriekCorner_open_top_of_zeroObjIso
import Theorems.hex_40.hex_b2.Thm_WeilConjectures_Etale_lerayShriekCorner_open_zero_tail_of_zeroObjIso
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app
import Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.r2cnShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_open_app_of_zeroObjIso`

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

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem cn_tail {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) (n : ℕ) (a : ℤ)
    (ha : ((n : ℕ) : ℤ) = a) (hb : a = ((n : ℕ) : ℤ)) :
    (shriekHigherNatIso (ι ≫ k) q n).inv.app (G.obj x) ≫
      eqToHom (congrArg (fun m ↦ (Hp (SmallEtaleAbelianSheaf S) m).obj
        ((lerayShriekAb (ι ≫ k) q).obj ((G ⋙ Sp _ 0).obj x))) ha) ≫
      (Hp (SmallEtaleAbelianSheaf S) a).map
          ((derivedPush q).map ((pPSC ι k).hom.app ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))) ≫
        (Hp (SmallEtaleAbelianSheaf S) a).map
            ((derivedPush q).map
              ((pullPlus (shriek k)).map
                ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))))) ≫
          (Hp (SmallEtaleAbelianSheaf S) a).map ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
            (Hp (SmallEtaleAbelianSheaf S) a).map
                ((derivedPush q).map
                  ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
                    (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
                      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
              eqToHom (congrArg (fun m => (Hp (SmallEtaleAbelianSheaf S) m).obj _) hb) ≫
              (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) ((n : ℕ) : ℤ)).map
                  ((exactPlusSingleNatIso (shriek k) 0).inv.app
                    ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((r2cF₂ ι G).obj x))) ≫
                (derivedShriekHigher k q ((n : ℕ) : ℤ)).map
                    ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q ((n : ℕ) : ℤ)).map
                      ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
                        ((shriek ι).obj (G.obj x))) ≫
                    (shriekHigherNatIso k q n).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) =
    (higherDirectImage q n).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
      (RfShriek.higher k q n).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x))) := by
  subst hb
  simp only [eqToHom_refl, Category.id_comp]
  have h := lerayShriekCorner_open_zero_tail_of_zeroObjIso ι k q G x n
  rw [show (rfShriekObjIso (ι ≫ k) q n (G.obj x)).hom = 𝟙 _ from rfl,
    show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.id_comp, Category.comp_id] at h
  exact h

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- The Leray corner in degree $(d,0)$ when the first step is an open immersion with identity compactification -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S Q : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (ι : X ⟶ Y) [IsOpenImmersion ι]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hq : LocallyProjective K q) (hr : LocallyProjective K (𝟙 Y))
    (h : (ι ≫ k) ≫ q = ((ι ≫ 𝟙 Y) ≫ k) ≫ q) (ℓ : ℕ)
    (d : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) :
    (lerayShriekCorner w (ι ≫ k) q k q ι (𝟙 Y) hq hq hr h d 0 ℓ hd hS G hG ht).hom.app x =
      (rfShriekObjIso (ι ≫ k) q (2 * (d + 0)) (G.obj x)).hom ≫ (higherDirectImage q (2 * (d + 0))).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
        (RfShriek.higher k q (2 * d)).map ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x))) ≫
        (RfShriek.higher k q (2 * d)).map (rfShriekZeroObjIso ι (G.obj x)).inv := by
  rw [show (rfShriekObjIso (ι ≫ k) q (2 * (d + 0)) (G.obj x)).hom = 𝟙 _ from rfl, Category.id_comp,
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
  have hg := congrArg (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))).map
    (derivedPushCompositionNatIso_id_left q ((pullPlus (shriek (ι ≫ k))).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))
  rw [Functor.map_comp] at hg
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hg]
  simp only [eqToIso.inv, Iso.symm_hom, eqToHom_app, eqToHom_map, eqToHom_trans_assoc]
  erw [eqToHom_refl, Category.id_comp ((derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map
    ((shriekHigherNatIso ι (𝟙 Y) (2 * 0)).hom.app (G.obj x)) ≫
      (shriekHigherNatIso k q (2 * d)).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)))]
  haveI : ∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y)).obj x).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => inferInstanceAs (((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)).IsLE _)
  have hw := fun {Z : SmallEtaleAbelianSheaf S} (u : _ ⟶ Z) =>
    (lerayShriekCorner_open_top_of_zeroObjIso ι k q hq ℓ d hd hS G ht x u).trans
      (by rw [show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
        Category.id_comp])
  rw [hw]
  exact cn_tail ι k q G x (2 * d) (((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ)) (by push_cast; ring) (by push_cast; ring)

end WeilConjectures.Etale
end

end
