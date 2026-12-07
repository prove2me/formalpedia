-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_proper_zero_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T07:43:53.963486+00:00
-- url     : https://prove2.me/submissions/280195cb-23de-4f10-b1e1-ae0bb65f4c6e

import Mathlib
import Definitions.hex_c6.hex_93.Def_WeilConjectures_Etale_LerayShriekCornerFiniteZeroAppDefs
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app
import Theorems.hex_2a.hex_54.Thm_WeilConjectures_Etale_lerayShriekTopRead_finite_zero_app_of_objIso
import Theorems.hex_99.hex_b3.Thm_WeilConjectures_Etale_shriekHigherNatIso_zero_readH0
import Theorems.hex_f6.hex_55.Thm_WeilConjectures_Etale_shriekHigherNatIso_zero_readH0_prime

attribute [local instance] WeilConjectures.Etale.c13rShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_proper_zero_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveCompositionNatIso exactPlusSingleNatIso shriekHigherNatIso rightDerivedExactNatIso rightDerivedPlusReadNatIso)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem cr_nat {𝒜 𝒮 : Type*} [Category* 𝒜] [Category* 𝒮] {F : 𝒜 ⥤ 𝒮} {U V : 𝒮} {a b : 𝒜}
    {A : U ⟶ V} {B : V ⟶ F.obj b} {C : U ⟶ F.obj a} {f : a ⟶ b} {g : b ⟶ a}
    (n : A ≫ B = C ≫ F.map f) (hf : f ≫ g = 𝟙 _) : A ≫ B ≫ F.map g = C := by
  rw [← Category.assoc, n, Category.assoc, ← F.map_comp, hf, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem zr_tail {𝒞Q 𝒞 𝒮 : Type*} [Category* 𝒞Q] [Category* 𝒞] [Category* 𝒮] {R : 𝒞Q ⥤ 𝒞}
    {H : 𝒞 ⥤ 𝒮} {Q0 Q1 Q2 Q3 : 𝒞Q} {C0 C1 C7 : 𝒞} {A X1 X2 X3 X4 Yp Vq Vp : 𝒮}
    {e : Q0 ⟶ Q1} {SKinv : Q1 ⟶ Q2} {einvH : Q2 ⟶ Q3} {KS : Q3 ⟶ Q0} {SKhom : Q2 ⟶ Q1} {einvZ : Q1 ⟶ Q0}
    {sjinv : A ⟶ H.obj C0} {sjhom : H.obj C0 ⟶ A} {lpc : C0 ⟶ C1} {LFI : C1 ⟶ R.obj Q0}
    {a : H.obj (R.obj Q0) ⟶ X1} {skqB : X1 ⟶ X2} {hr' : X2 ⟶ X3} {hq' : X3 ⟶ X4} {skqZ : H.obj (R.obj Q0) ⟶ X3}
    {RC : C1 ⟶ R.obj Q1} {p1 : C0 ⟶ C7} {hp' : A ⟶ Yp} {Ψ : Yp ⟶ X4}
    {ρq₁ : H.obj (R.obj Q1) ⟶ Vq} {ρq₂ : Vq ⟶ X4} {ρp₁ : H.obj C7 ⟶ Vp} {ρp₂ : Vp ⟶ Yp}
    (n5 : SKhom ≫ einvZ = einvH ≫ KS) (hc : SKinv ≫ SKhom = 𝟙 _) (he : e ≫ einvZ = 𝟙 _)
    (hn4 : a ≫ skqB ≫ hr' = skqZ) (hkq : skqZ ≫ hq' = H.map (R.map e) ≫ ρq₁ ≫ ρq₂)
    (hsplit : RC = LFI ≫ R.map e) (hΨ : H.map (lpc ≫ RC) ≫ ρq₁ ≫ ρq₂ = H.map p1 ≫ ρp₁ ≫ ρp₂ ≫ Ψ)
    (hjp : sjhom ≫ hp' = H.map p1 ≫ ρp₁ ≫ ρp₂) (hinv : sjinv ≫ sjhom = 𝟙 _) :
    sjinv ≫ H.map lpc ≫ H.map LFI ≫ H.map (R.map (e ≫ SKinv)) ≫ H.map (R.map einvH) ≫ H.map (R.map KS) ≫
      a ≫ skqB ≫ hr' ≫ hq' = hp' ≫ Ψ := by
  have hy : e ≫ SKinv ≫ einvH ≫ KS = 𝟙 _ := by rw [← n5, reassoc_of% hc, he]
  have hY : H.map (R.map (e ≫ SKinv)) ≫ H.map (R.map einvH) ≫ H.map (R.map KS) = 𝟙 _ := by
    simp only [← Functor.map_comp, Category.assoc, hy, CategoryTheory.Functor.map_id]
  have hL : H.map lpc ≫ H.map LFI ≫ H.map (R.map e) = H.map (lpc ≫ RC) := by
    rw [hsplit]; simp only [H.map_comp]
  rw [reassoc_of% hY, reassoc_of% hn4, hkq, reassoc_of% hL, hΨ, ← reassoc_of% hjp, reassoc_of% hinv]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Reading of the Leray corner in degrees $(0,0)$ for proper models with a finite middle step -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsFinite r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D)
    (Ψ : (smallEtalePushforward p).obj ((shriek j).obj (G.obj x)) ⟶
      (smallEtalePushforward q).obj ((shriek k).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))))
    (hΨ : (Hp _ ((0 : ℕ) : ℤ)).map ((lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h (G ⋙ Sp _ 0) hG).hom.app x ≫
        (derivedPush q).map ((pullPlus (shriek k)).map ((derivedPush r).map
            ((exactPlusSingleNatIso (shriek i) 0).hom.app (G.obj x)) ≫
            (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app
              ((Sp _ 0).obj ((shriek i).obj (G.obj x))) ≫
            (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj (G.obj x))) ≫
          (exactPlusSingleNatIso (shriek k) 0).hom.app ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x))))) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward q) 0).hom.app
          ((shriek k).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) ≫
        (smallEtalePushforward q).rightDerivedZeroIsoSelf.hom.app
          ((shriek k).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) =
      (Hp _ ((0 : ℕ) : ℤ)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app (G.obj x))) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward p) 0).hom.app ((shriek j).obj (G.obj x)) ≫
        (smallEtalePushforward p).rightDerivedZeroIsoSelf.hom.app ((shriek j).obj (G.obj x)) ≫ Ψ) :
    (lerayShriekCorner w j p k q i r hp hq hr h 0 0 ℓ hd hS G hG ht).hom.app x ≫
      (RfShriek.higher k q (2 * 0)).map
        (((higherDirectImageZeroIso r).hom.app ((shriek i).obj (G.obj x)) :
          (higherDirectImage r 0).obj ((shriek i).obj (G.obj x)) ⟶ ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) :
          (RfShriek.higher i r (2 * 0)).obj (G.obj x) ⟶ ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) ≫
      (((higherDirectImageZeroIso q).hom.app ((shriek k).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) :
          (higherDirectImage q 0).obj ((shriek k).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))) ⟶ _) :
          (RfShriek.higher k q (2 * 0)).obj ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x))) ⟶ _) =
    (((higherDirectImageZeroIso p).hom.app ((shriek j).obj (G.obj x)) :
        (higherDirectImage p 0).obj ((shriek j).obj (G.obj x)) ⟶ _) :
        (RfShriek.higher j p (2 * (0 + 0))).obj (G.obj x) ⟶ _) ≫ Ψ := by
  rw [lerayShriekCorner_app, lerayProjectiveEdgeNatIso_app]
  simp only [Category.assoc]
  erw [eqToHom_refl, eqToHom_refl]
  simp only [Category.id_comp]
  haveI : ∀ x, (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i r).obj x).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => inferInstanceAs (((lerayShriekAb i r).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)).IsLE _)
  rw [lerayShriekTopRead_finite_zero_app_of_objIso i r k q hq ℓ hd hS G ht x]
  erw [eqToHom_refl, Category.id_comp]
  rw [show (rfShriekObjIso i r (2 * 0) (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
    Category.id_comp]
  have n4 := (shriekHigherNatIso k q (2 * 0)).hom.naturality
    ((higherDirectImageZeroIso r).inv.app ((shriek i).obj (G.obj x)))
  have hn4 := cr_nat n4 (Iso.inv_hom_id_app (higherDirectImageZeroIso r) ((shriek i).obj (G.obj x)))
  have hkq := shriekHigherNatIso_zero_readH0 k q ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x)))
  have hjp := WeilConjectures.Etale.shriekHigherNatIso_zero_readH0_prime j p (G.obj x)
  have n5 := (exactPlusSingleNatIso (shriek k) 0).inv.naturality
    ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app
      ((smallEtalePushforward r).obj ((shriek i).obj (G.obj x))))
  simp only [Functor.comp_map] at n5
  exact zr_tail (R := derivedPush q) (H := Hp (SmallEtaleAbelianSheaf S) ((0 : ℕ) : ℤ)) n5
    (by erw [← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]; rfl)
    (Iso.hom_inv_id_app _ _) hn4 hkq (Functor.map_comp _ _ _) hΨ hjp
    (Iso.inv_hom_id_app _ _)

end WeilConjectures.Etale
end

end
