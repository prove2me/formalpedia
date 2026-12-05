-- Prove2me | solution 1 for WeilConjectures.Etale.nativeCorner_exchange_eq_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T22:48:41.432121+00:00
-- url     : https://prove2.me/submissions/90d52023-1d87-4773-a0d5-1369352d2158

import Mathlib
import Theorems.hex_75.hex_35.Thm_WeilConjectures_PoincareDuality_TraceFK_finiteCurve_lerayShriekTopReadNatIso_fac
import Theorems.hex_eb.hex_c4.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_eq_throughOpen
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app
import Theorems.hex_5e.hex_67.Thm_WeilConjectures_Etale_nativeCorner_finiteModel_app
import Theorems.hex_22.hex_d8.Thm_WeilConjectures_Etale_openExchange_degreeZero_core

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeCorner_exchange_eq_kappa`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance sq10ShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriekHigher_app {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n : ℕ)
    (Λ : SmallEtaleAbelianSheaf X) :
    (shriekHigherNatIso j p n).hom.app Λ =
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ)) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward p) n ≪≫
          (higherDirectImageRightDerivedNatIso p n).symm).hom.app ((shriek j).obj Λ) := by
  simp only [shriekHigherNatIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.comp_map]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (congrArg _ (Category.id_comp _)))

private lemma mapmap_hom_inv {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] (R : 𝒜 ⥤ ℬ)
    (H : ℬ ⥤ 𝒞) {X Y : 𝒜} (e : X ≅ Y) : H.map (R.map e.hom) ≫ H.map (R.map e.inv) = 𝟙 _ := by
  simp [← Functor.map_comp]

private lemma inv_eq_of_hom_eq {𝒞 : Type*} [Category* 𝒞] {X Y Z : 𝒞} (e : X ≅ Y) (f : X ⟶ Z) (g : Z ≅ Y)
    (fi : Z ⟶ X) (hf : f ≫ fi = 𝟙 _) (h : e.hom = f ≫ g.hom) : e.inv = g.inv ≫ fi := by
  rw [← cancel_epi e.hom, e.hom_inv_id, h, Category.assoc, g.hom_inv_id_assoc, hf]

private lemma chase3 {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (R : 𝒟 ⥤ 𝒞)
    {X₀ X₁ : 𝒞} {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ : 𝒟}
    (rpj : X₀ ⟶ X₁) (eqC : X₁ ⟶ X₁) (compJ : X₁ ⟶ R.obj Y₀) (cinv : Y₀ ⟶ Y₁) (cdi : Y₁ ⟶ Y₈) (Se : Y₈ ⟶ Y₂)
    (cdiS : Y₁ ⟶ Y₂) (eKinv : Y₂ ⟶ Y₃) (kθ : Y₃ ⟶ Y₄) (eK : Y₄ ⟶ Y₅) (Sθ : Y₅ ⟶ Y₆) (compS : X₀ ⟶ R.obj Y₇)
    (rpjD : Y₇ ⟶ Y₀) (Skθ : Y₂ ⟶ Y₅) (eKA : Y₃ ⟶ Y₂) (Sw : Y₈ ⟶ Y₆) (u : Y₇ ⟶ Y₆)
    (heq : eqC = 𝟙 _) (n1 : rpj ≫ compJ = compS ≫ R.map rpjD) (n2 : kθ ≫ eK = eKA ≫ Skθ)
    (hinv : eKinv ≫ eKA = 𝟙 _) (hc : cdiS = cdi ≫ Se) (hS : Sw = Se ≫ Skθ ≫ Sθ)
    (d : rpjD ≫ cinv ≫ cdi ≫ Sw = u) :
    rpj ≫ (eqC ≫ compJ ≫ R.map cinv) ≫ R.map cdiS ≫ R.map eKinv ≫ R.map kθ ≫ R.map eK ≫ R.map Sθ =
      compS ≫ R.map u := by
  subst heq hc hS d
  simp only [Category.id_comp, Category.assoc]
  rw [reassoc_of% n1]
  congr 1
  simp only [← Functor.map_comp, Category.assoc]
  rw [reassoc_of% n2, reassoc_of% hinv]

private lemma chaseS {𝒮 𝒟 : Type*} [Category* 𝒮] [Category* 𝒟] (H : 𝒟 ⥤ 𝒮)
    {D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ : 𝒟} {Z₀ Z₁ Z₂ : 𝒮}
    (x₁ : D₀ ⟶ D₁) (x₂ : D₁ ⟶ D₂) (x₃ : D₂ ⟶ D₃) (x₄ : D₃ ⟶ D₄) (x₅ : D₄ ⟶ D₅) (x₆ : D₅ ⟶ D₆) (x₇ : D₆ ⟶ D₇)
    (y : D₀ ⟶ D₇) (h3 : x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆ ≫ x₇ = y)
    (Ehom : Z₀ ⟶ Z₁) (Rθ : Z₁ ⟶ Z₂) (θjpInv : Z₀ ⟶ H.obj D₁) (bPinv : Z₀ ⟶ H.obj D₀)
    (e1 : H.obj D₁ ⟶ H.obj D₁) (HC : H.obj D₁ ⟶ H.obj D₂) (TR : H.obj D₂ ⟶ H.obj D₃)
    (eKinv : H.obj D₃ ⟶ H.obj D₄) (e2 : H.obj D₄ ⟶ H.obj D₄) (dθ : H.obj D₄ ⟶ H.obj D₅)
    (θkq : H.obj D₅ ⟶ Z₁) (bQk : H.obj D₆ ⟶ Z₁) (bQp : H.obj D₇ ⟶ Z₂) (aInv : Z₀ ⟶ H.obj D₀)
    (H2α : H.obj D₀ ⟶ H.obj D₇)
    (hb : Ehom = θjpInv ≫ e1 ≫ HC ≫ TR ≫ eKinv ≫ e2 ≫ dθ ≫ θkq)
    (t1 : θjpInv = bPinv ≫ H.map x₁) (he1 : e1 = 𝟙 _) (hHC : HC = H.map x₂) (hTR : TR = H.map x₃) (hK : eKinv = H.map x₄)
    (he2 : e2 = 𝟙 _) (hd : dθ = H.map x₅) (t2 : θkq = H.map x₆ ≫ bQk) (t3 : bQk ≫ Rθ = H.map x₇ ≫ bQp)
    (ta : aInv = bPinv) (hα : H2α = H.map y) :
    Ehom ≫ Rθ = aInv ≫ H2α ≫ bQp := by
  subst hb t1 he1 hHC hTR hK he2 hd t2 ta hα
  rw [← h3]
  simp only [Functor.map_comp, Category.assoc, Category.id_comp, t3]

set_option backward.isDefEq.respectTransparency.types false in

/-- Two identifications of the curve corner coincide -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (A : Type) [CommRing A]
    [Algebra K A] (ℓ : ℕ) [Fact ℓ.Prime] {U M P : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (i : U ⟶ M) [IsOpenImmersion i] [QuasiCompact i] (t : M ⟶ P) [IsOpenImmersion t] (p : P ⟶ P1 A) [IsFinite p]
    (hpP : LocallyProjective K p) (r : M ⟶ Spec (.of (Polynomial A))) [IsFinite r] (hA : IsPullback t r p (P1.ιU A))
    [LocallyOfFiniteType ((p ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (Polynomial A)))]
    (hp : LocallyProjective K (p ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A)) (hr : LocallyProjective K r)
    (hfac : (i ≫ t) ≫ (p ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s}) ≤ 1)
    (he : ∀ y : Spec (.of (Polynomial A)), topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Spec (.of (Polynomial A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) (ν : ℕ) :
    let F := (shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf (Spec (.of A))) 2
    let Pp := smallEtalePushforward p
    let a := rightDerivedPlusReadNatIso (smallEtalePushforward (p ≫ P1.π A)) 2 ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ P1.π A) 2).symm
    let b := rightDerivedPlusReadNatIso (smallEtalePushforward (P1.π A)) 2 ≪≫
      (higherDirectImageRightDerivedNatIso (P1.π A) 2).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫ (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p (P1.π A)).hom.app (SP.obj F) ≫ (derivedPush (P1.π A)).map u
    (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t) (p ≫ P1.π A) (P1.ιU A)
        (P1.π A) i r hp hπ hr hfac 1 0 ℓ hd he hY hS).hom.app ν ≫
      (higherDirectImage (P1.π A) (2 * 1)).map ((sq10Exchange i t r p (P1.ιU A) hA).app ((CurveTr.Dsh ℓ U).obj ν)) =
    a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F) := by
  dsimp only
  have hb := nativeCorner_finiteModel_app A ℓ i t p r hp hπ hr hfac hd he hY hS ν
  have ha := lerayProjectiveCompositionNatIso_eq_throughOpen (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (i ≫ t) p (P1.ιU A) (P1.π A) i r hp hπ hr hpP hfac t hA rfl (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
    (constantLevelComplex_isLevel ℓ U)
  have hCn : (lerayProjectiveCompositionNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t)
      (p ≫ P1.π A) (P1.ιU A) (P1.π A) i r hp hπ hr hfac (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
      (constantLevelComplex_isLevel ℓ U)).hom =
      (lerayThroughOpenIso t r p hpP (P1.ιU A) hA i (P1.π A) (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
        (constantLevelComplex_isLevel ℓ U)).hom := by
    rw [ha, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp]
  have hC := (NatTrans.congr_app hCn ν).trans (lerayThroughOpenIso_hom_app t r p hpP (P1.ιU A) hA i (P1.π A)
    (CurveTr.Dsh ℓ U ⋙ Sp _ 0) (constantLevelComplex_isLevel ℓ U) ν)
  have h5 := finiteCurve_lerayShriekTopReadNatIso_fac i r (P1.ιU A) (P1.π A) hπ ℓ hd hS ν
  have hdd := openExchange_degreeZero_core ℓ i t r p hpP (P1.ιU A) hA ν
  have tj := shriekHigher_app (i ≫ t) (p ≫ P1.π A) (2 * (1 + 0)) ((CurveTr.Dsh ℓ U).obj ν)
  have tk := shriekHigher_app (P1.ιU A) (P1.π A) (2 * 1) ((RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν))
  have t1 := inv_eq_of_hom_eq ((shriekHigherNatIso (i ≫ t) (p ≫ P1.π A) (2 * (1 + 0))).app ((CurveTr.Dsh ℓ U).obj ν)) _
    ((rightDerivedPlusReadNatIso (smallEtalePushforward (p ≫ P1.π A)) (2 * (1 + 0)) ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ P1.π A) (2 * (1 + 0))).symm).app ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)))
    ((Hp _ ((2 * (1 + 0) : ℕ) : ℤ)).map ((derivedPush (p ≫ P1.π A)).map
      ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app ((CurveTr.Dsh ℓ U).obj ν))))
    (mapmap_hom_inv (derivedPush (p ≫ P1.π A)) (Hp _ ((2 * (1 + 0) : ℕ) : ℤ))
      ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).app ((CurveTr.Dsh ℓ U).obj ν)))
    tj
  generalize exactPlusSingleNatIso (shriek (P1.ιU A)) 0 = η at hb tk
  have n1 := (derivedPushCompositionNatIso p (P1.π A)).hom.naturality
    ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app ((CurveTr.Dsh ℓ U).obj ν))
  simp only [Functor.comp_map] at n1
  have n2 := η.hom.naturality
    ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν))
  simp only [Functor.comp_map] at n2
  have hinv := η.inv_hom_id_app
    ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))
  have t3 := (rightDerivedPlusReadNatIso (smallEtalePushforward (P1.π A)) (2 * 1) ≪≫
    (higherDirectImageRightDerivedNatIso (P1.π A) (2 * 1)).symm).hom.naturality
      ((sq10Exchange i t r p (P1.ιU A) hA).app ((CurveTr.Dsh ℓ U).obj ν))
  simp only [Functor.comp_map] at t3
  have : ∀ x : ℕ, ((((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r) ⋙ WeilConjectures.TraceFormula.Additivity.pullPlus (shriek (P1.ιU A))).obj x).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r (P1.ιU A)
  have : ∀ x : ℕ, ((((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r) ⋙ WeilConjectures.TraceFormula.Additivity.pullPlus (shriek (P1.ιU A))).obj x).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r (P1.ιU A)
  have h3 := chase3 (derivedPush (P1.π A))
    ((derivedPush (p ≫ P1.π A)).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app ((CurveTr.Dsh ℓ U).obj ν)))
    (𝟙 _)
    ((derivedPushCompositionNatIso p (P1.π A)).hom.app
      ((WeilConjectures.TraceFormula.Additivity.pullPlus (shriek (i ≫ t))).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))
    ((lerayOpenExchangeNatIso t r p hpP (P1.ιU A) hA i (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
      (constantLevelComplex_isLevel ℓ U)).inv.app ν)
    ((concentratedDiagramIso (((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r) ⋙ WeilConjectures.TraceFormula.Additivity.pullPlus (shriek (P1.ιU A))) 0).hom.app ν)
    ((Sp _ 0).map ((exactPlusHomologyNatIso (shriek (P1.ιU A)) 0).hom.app
      (((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj ν)))
    _
    (η.inv.app
      ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν))))
    ((WeilConjectures.TraceFormula.Additivity.pullPlus (shriek (P1.ιU A))).map
      ((Sp _ 0).map ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν))))
    (η.hom.app ((RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν)))
    ((Sp _ 0).map ((sq10Exchange i t r p (P1.ιU A) hA).app ((CurveTr.Dsh ℓ U).obj ν)))
    ((derivedPushCompositionNatIso p (P1.π A)).hom.app ((Sp _ 0).obj ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν))))
    ((derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app ((CurveTr.Dsh ℓ U).obj ν)))
    ((Sp _ 0).map ((shriek (P1.ιU A)).map ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν))))
    (η.hom.app
      ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν))))
    ((Sp _ 0).map ((exactPlusHomologyNatIso (shriek (P1.ιU A)) 0).hom.app
      (((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj ν) ≫
      (shriek (P1.ιU A)).map ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν)) ≫
      (sq10Exchange i t r p (P1.ιU A) hA).app ((CurveTr.Dsh ℓ U).obj ν)))
    ((rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)))
    rfl n1 n2 hinv rfl
    ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg _ (CategoryTheory.Functor.map_comp _ _ _))) hdd
  refine chaseS (Hp _ 2) _ _ _ _ _ _ _ _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb t1 rfl
    (congrArg (Hp _ 2).map (hC.trans (Category.id_comp _).symm)) ?_ rfl rfl rfl tk t3.symm rfl rfl
  refine Eq.trans ?_ h5
  refine congrArg (fun e : (_ : ℕ ⥤ _) ≅ _ => NatTrans.app e.hom ν) ?_
  rfl

end WeilConjectures.Etale
end

end
