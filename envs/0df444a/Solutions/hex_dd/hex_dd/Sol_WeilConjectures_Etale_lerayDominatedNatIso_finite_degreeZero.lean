-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_finite_degreeZero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T21:15:35.220976+00:00
-- url     : https://prove2.me/submissions/0c6a323e-706b-4244-9029-e52877ec6be9

import Mathlib
import Definitions.hex_b4.hex_a4.Def_WeilConjectures_Etale_LerayDominatedNatIsoFiniteDegreeZeroDefs
import Theorems.hex_49.hex_ef.Thm_WeilConjectures_Etale_dominatedExchange_keyIdentity
import Theorems.hex_8b.hex_c0.Thm_WeilConjectures_Etale_lerayDominatedNatIso_eq_through
import Theorems.hex_bc.hex_a6.Thm_WeilConjectures_Etale_lerayThroughOpenIso_degreeZero

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.ratEShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_finite_degreeZero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem cde_hd {𝒟 𝒜 ℬ : Type*} [Category* 𝒟] [Category* 𝒜] [Category* ℬ] {E : 𝒟 ⥤ 𝒜}
    {F F' : 𝒜 ⥤ ℬ} {G : 𝒜 ⥤ 𝒜} (L : 𝒜 ⥤ ℬ) (h : E ⋙ F = E ⋙ F') (T : E ⋙ F' ≅ E ⋙ (G ⋙ L))
    (σ : G ≅ 𝟭 𝒜) (ν : 𝒟) :
    (eqToIso h ≪≫ T ≪≫ Functor.isoWhiskerLeft E (Functor.isoWhiskerRight σ L ≪≫ Functor.leftUnitor L)).hom.app ν =
      eqToHom (by rw [h]) ≫ T.hom.app ν ≫ L.map (σ.hom.app (E.obj ν)) := by
  simp [eqToHom_app]

private theorem cde_transport {X Y S : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
    (h : i = i') (q : Y ⟶ S) [IsFinite q] (Λ : SmallEtaleAbelianSheaf X) :
    eqToHom (by subst h; rfl : (derivedPush q).obj ((pullPlus (shriek i)).obj ((Sp _ 0).obj Λ)) =
        (derivedPush q).obj ((pullPlus (shriek i')).obj ((Sp _ 0).obj Λ))) ≫
        (derivedPush q).map ((exactPlusSingleNatIso (shriek i') 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((shriek i').obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((shriek i').obj Λ) ≫
        (Sp _ 0).map ((smallEtalePushforward q).map
          (eqToHom (by subst h; rfl : (shriek i').obj Λ = (shriek i).obj Λ))) =
      (derivedPush q).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((shriek i).obj Λ) := by
  subst h
  simp

private theorem rte_f5 {ℰ ℬ ℱ 𝒟 : Type*} [Category* ℰ] [Category* ℬ] [Category* ℱ] [Category* 𝒟]
    {Pjp : ℰ ⥤ ℱ} {Pp : ℬ ⥤ ℱ} {Pj : ℰ ⥤ ℬ} (S : ℱ ⥤ 𝒟) (C : Pj ⋙ Pp ≅ Pjp) {F F' : ℰ} (e : F ⟶ F') :
    S.map (C.inv.app F) ≫ S.map (Pp.map (Pj.map e)) = S.map (Pjp.map e) ≫ S.map (C.inv.app F') := by
  have n := C.inv.naturality e
  simp only [Functor.comp_map] at n
  rw [← S.map_comp, ← S.map_comp, n]

private theorem rte_x {ℬ ℱ 𝒟 : Type*} [Category* ℬ] [Category* ℱ] [Category* 𝒟] (S : ℱ ⥤ 𝒟) (Pq : ℬ ⥤ ℱ)
    {B₀ B₁ B₂ B₃ : ℬ} (A : B₀ ⟶ B₁) (θ : B₁ ⟶ B₂) (T : B₂ ⟶ B₃) (x : B₀ ⟶ B₃) (hx : x = A ≫ θ ≫ T) :
    S.map (Pq.map x) = S.map (Pq.map (A ≫ θ)) ≫ S.map (Pq.map T) := by
  subst hx
  rw [← S.map_comp, ← Pq.map_comp, Category.assoc]

private theorem rte_main1 {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {R : 𝒞 ⥤ 𝒟}
    {Z₀ Z₁ Z₅ Z₆ Z₈ Z₉ Z₁₀ Z₁₁ Z₁₂ : 𝒟} {W₂ W₃ W₄ W₇ : 𝒞}
    {Dom : Z₀ ⟶ R.obj W₃} {t0 : Z₀ ⟶ Z₁} {TO : Z₁ ⟶ R.obj W₂} {spiJ : W₂ ⟶ W₃} {εΛ : W₃ ⟶ W₄}
    {Sg : W₄ ⟶ W₇} {v1 : R.obj W₇ ⟶ Z₈} {v2 : Z₈ ⟶ Z₉} {u1 : R.obj W₄ ⟶ Z₅} {u2 : Z₅ ⟶ Z₆}
    {Pg : Z₅ ⟶ Z₈} {Sg' : Z₆ ⟶ Z₉} {s1 : Z₁ ⟶ Z₁₀} {s2 : Z₁₀ ⟶ Z₁₁} {s3 : Z₁₁ ⟶ Z₁₂} {sC : Z₁₂ ⟶ Z₉}
    (hd : Dom = t0 ≫ TO ≫ R.map spiJ)
    (hF1 : TO ≫ R.map (spiJ ≫ εΛ ≫ Sg) ≫ v1 ≫ v2 = s1 ≫ s2 ≫ s3 ≫ sC)
    (n1 : R.map Sg ≫ v1 = u1 ≫ Pg) (n2 : Pg ≫ v2 = u2 ≫ Sg') :
    Dom ≫ R.map εΛ ≫ u1 ≫ u2 ≫ Sg' = t0 ≫ s1 ≫ s2 ≫ s3 ≫ sC := by
  subst hd
  have hR : R.map spiJ ≫ R.map εΛ ≫ R.map Sg = R.map (spiJ ≫ εΛ ≫ Sg) := by
    rw [R.map_comp, R.map_comp]
  simp only [Category.assoc]
  rw [← n2, ← reassoc_of% n1, reassoc_of% hR, hF1]

private theorem rte_main2 {𝒟 : Type*} [Category* 𝒟] {Z₀ Z₁ Y₁ Y₂ Y₃ Z₆ Z₉ Z₁₀ Z₁₁ Z₁₂ Z₁₃ Z₁₄ Z₁₅ Z₁₆ : 𝒟}
    {Dom : Z₀ ⟶ Y₁} {e₁ : Y₁ ⟶ Y₂} {e₂ : Y₂ ⟶ Y₃} {e₃ : Y₃ ⟶ Z₆} {Sg' : Z₆ ⟶ Z₉} {t0 : Z₀ ⟶ Z₁}
    {s1 : Z₁ ⟶ Z₁₀} {s2 : Z₁₀ ⟶ Z₁₁} {s3 : Z₁₁ ⟶ Z₁₂} {sC : Z₁₂ ⟶ Z₉} {Se : Z₁₂ ⟶ Z₁₅} {r1 : Z₀ ⟶ Z₁₃}
    {r2 : Z₁₃ ⟶ Z₁₄} {r3 : Z₁₄ ⟶ Z₁₅} {Sψ : Z₁₅ ⟶ Z₁₆} {T : Z₉ ⟶ Z₁₆} {X' : Z₆ ⟶ Z₁₆}
    (h1 : Dom ≫ e₁ ≫ e₂ ≫ e₃ ≫ Sg' = t0 ≫ s1 ≫ s2 ≫ s3 ≫ sC)
    (hF4 : t0 ≫ s1 ≫ s2 ≫ s3 ≫ Se = r1 ≫ r2 ≫ r3) (hF5 : sC ≫ T = Se ≫ Sψ) (hX : X' = Sg' ≫ T) :
    Dom ≫ e₁ ≫ e₂ ≫ e₃ ≫ X' = r1 ≫ r2 ≫ r3 ≫ Sψ := by
  subst hX
  have h := congrArg (· ≫ T) h1
  simp only [Category.assoc] at h
  rw [h, hF5, ← reassoc_of% hF4]

private theorem rte_objEq {X Y S : Scheme.{0}} {i i' : X ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion i']
    (h : i = i') (q : Y ⟶ S) (Λ : SmallEtaleAbelianSheaf X) :
    (derivedPush q).obj ((pullPlus (shriek i)).obj ((Sp _ 0).obj Λ)) =
      (derivedPush q).obj ((pullPlus (shriek i')).obj ((Sp _ 0).obj Λ)) := by
  subst h; rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem rte_stage1a {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X W Q S : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q) [IsFinite a]
    (ha : LocallyProjective K a) (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k)
    (q : Q ⟶ S) [IsFinite q] (ν : ℕ) :
    (lerayThroughOpenIso u (𝟙 X) a ha k H (𝟙 X) q (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X)).hom.app ν ≫
      (derivedPush q).map ((pullPlus (shriek k)).map
          ((Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫
            Functor.leftUnitor _ ≪≫ pushIdPlus X).hom.app ((Sp _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (exactPlusSingleNatIso (shriek k) 0).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
        (Sp _ 0).map ((shriek k).map ((shriekIdIso X).inv.app ((CurveTr.Dsh ℓ X).obj ν) ≫
            (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
            (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
          (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((smallEtalePushforward a).obj ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((smallEtalePushforward a).obj ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν))) =
    (derivedPush (a ≫ q)).map ((exactPlusSingleNatIso (shriek (𝟙 X ≫ u)) 0).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (rightDerivedExactNatIso (smallEtalePushforward (a ≫ q))).hom.app ((Sp _ 0).obj ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward (a ≫ q)) 0).hom.app ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (Sp _ 0).map ((smallEtalePushforwardComp a q).inv.app ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν))) := by
  have hcdo := lerayThroughOpenIso_degreeZero ℓ (𝟙 X) u (𝟙 X) a ha k H q ν
  have hKI := dominatedExchange_keyIdentity ℓ u a k H ν
  exact (congrArg (fun m => (lerayThroughOpenIso u (𝟙 X) a ha k H (𝟙 X) q (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X)).hom.app ν ≫ (derivedPush q).map m ≫
      (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((smallEtalePushforward a).obj ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((smallEtalePushforward a).obj ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν)))) hKI).trans hcdo

set_option backward.isDefEq.respectTransparency.types false in

private theorem rte_stage1 {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X W Q S : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q) [IsFinite a]
    (ha : LocallyProjective K a) (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k)
    (q : Q ⟶ S) [IsFinite q] (ν : ℕ) :
    (lerayDominatedNatIso k q a ha u H (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X)).hom.app ν ≫
      (derivedPush q).map ((exactPlusSingleNatIso (shriek k) 0).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((shriek k).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((shriek k).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (Sp _ 0).map ((smallEtalePushforward q).map
        ((shriek k).map ((shriekIdIso X).inv.app ((CurveTr.Dsh ℓ X).obj ν) ≫
            (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
            (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
          (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app ((CurveTr.Dsh ℓ X).obj ν))) =
    eqToHom (rte_objEq (Category.id_comp u).symm (a ≫ q) ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (derivedPush (a ≫ q)).map ((exactPlusSingleNatIso (shriek (𝟙 X ≫ u)) 0).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (rightDerivedExactNatIso (smallEtalePushforward (a ≫ q))).hom.app
        ((Sp _ 0).obj ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward (a ≫ q)) 0).hom.app ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (Sp _ 0).map ((smallEtalePushforwardComp a q).inv.app ((shriek (𝟙 X ≫ u)).obj ((CurveTr.Dsh ℓ X).obj ν))) := by
  have hck := lerayDominatedNatIso_eq_through u a ha k H q (constantLevelComplex ℓ X)
    (constantLevelComplex_isLevel ℓ X)
  have hd := (congrArg (fun e => e.hom.app ν) hck).trans (cde_hd _ _ _ _ ν)
  have h1a := rte_stage1a ℓ u a ha k H q ν
  have n1 := (rightDerivedExactNatIso (smallEtalePushforward q)).hom.naturality
    ((Sp _ 0).map ((shriek k).map ((shriekIdIso X).inv.app ((CurveTr.Dsh ℓ X).obj ν) ≫
        (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app ((CurveTr.Dsh ℓ X).obj ν)))
  have n2 := (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.naturality
    ((shriek k).map ((shriekIdIso X).inv.app ((CurveTr.Dsh ℓ X).obj ν) ≫
        (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (sq10Exchange (𝟙 X) u (𝟙 X) a k H).app ((CurveTr.Dsh ℓ X).obj ν))
  exact rte_main1 (R := derivedPush q) hd h1a n1 n2

set_option backward.isDefEq.respectTransparency.types false in

/-- The dominated comparison in degree zero for a finite refinement -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X W Q S : Scheme.{0}} (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q) [IsFinite a]
    (ha : LocallyProjective K a) (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k)
    (q : Q ⟶ S) [IsFinite q] (ν : ℕ) :
    let Λ := (CurveTr.Dsh ℓ X).obj ν
    (lerayDominatedNatIso k q a ha u H (constantLevelComplex ℓ X)
        (constantLevelComplex_isLevel ℓ X)).hom.app ν ≫
      (derivedPush q).map ((exactPlusSingleNatIso (shriek k) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward q)).hom.app ((Sp _ 0).obj ((shriek k).obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward q) 0).hom.app ((shriek k).obj Λ) ≫
      (Sp _ 0).map ((smallEtalePushforward q).map (dominatedExchange u a k H Λ)) =
    (derivedPush (a ≫ q)).map ((exactPlusSingleNatIso (shriek u) 0).hom.app Λ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward (a ≫ q))).hom.app ((Sp _ 0).obj ((shriek u).obj Λ)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward (a ≫ q)) 0).hom.app ((shriek u).obj Λ) ≫
      (Sp _ 0).map ((smallEtalePushforwardComp a q).inv.app ((shriek u).obj Λ)) := by
  dsimp only
  have h1 := rte_stage1 ℓ u a ha k H q ν
  have hF4 := cde_transport (Category.id_comp u).symm (a ≫ q) ((CurveTr.Dsh ℓ X).obj ν)
  have hF5 := rte_f5 (Sp (SmallEtaleAbelianSheaf S) 0) (smallEtalePushforwardComp a q)
    (eqToHom (shriek_obj_congr (Category.id_comp u) ((CurveTr.Dsh ℓ X).obj ν)))
  have hX := rte_x (Sp (SmallEtaleAbelianSheaf S) 0) (smallEtalePushforward q)
    ((shriek k).map ((shriekIdIso X).inv.app ((CurveTr.Dsh ℓ X).obj ν) ≫
      (smallEtalePushforwardId X).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (higherDirectImageZeroIso (𝟙 X)).inv.app ((shriek (𝟙 X)).obj ((CurveTr.Dsh ℓ X).obj ν))))
    ((sq10Exchange (𝟙 X) u (𝟙 X) a k H).app ((CurveTr.Dsh ℓ X).obj ν))
    ((smallEtalePushforward a).map (eqToHom (shriek_obj_congr (Category.id_comp u) ((CurveTr.Dsh ℓ X).obj ν))))
    (dominatedExchange u a k H ((CurveTr.Dsh ℓ X).obj ν)) rfl
  exact rte_main2 h1 hF4 hF5 hX

end WeilConjectures.Etale
end

end
