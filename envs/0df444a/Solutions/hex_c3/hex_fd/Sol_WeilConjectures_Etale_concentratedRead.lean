-- Prove2me | solution 1 for WeilConjectures.Etale.concentratedRead
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:32.742689+00:00
-- url     : https://prove2.me/submissions/e01a2520-1720-4cfc-8f07-e11ae621be8d

import Mathlib
import Theorems.hex_54.hex_7c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteLerayInput_isGE
import Theorems.hex_c3.hex_2c.Thm_WeilConjectures_Homological_exactPlusSingle_homology
import Theorems.hex_dc.hex_dd.Thm_WeilConjectures_Etale_thetaZero

attribute [local instance] WeilConjectures.Etale.sq10dShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.concentratedRead`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.concentratedIso_homology WeilConjectures.PoincareDuality.TraceFK.homology_injective_concentrated WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK
open private concentratedIso_homology homology_injective_concentrated singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

set_option backward.isDefEq.respectTransparency.types false in

theorem concentratedDiagramIso_homology_fac_zero
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    [∀ x, (E.obj x).IsLE 0] [∀ x, (E.obj x).IsGE 0] (x : D) :
    let H := DerivedCategory.Plus.homologyFunctor A 0
    let c := Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A 0)
      (DerivedCategory.homologyFunctor A 0) ≪≫
        DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
    H.map ((concentratedDiagramIso E 0).hom.app x) ≫ c.hom.app (H.obj (E.obj x)) = 𝟙 _ := by
  exact concentratedIso_homology (E.obj x) 0

theorem homology_ext_concentrated_zero
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {K L : DerivedCategory.Plus A}
    [K.IsLE 0] [K.IsGE 0] [L.IsLE 0] [L.IsGE 0]
    {f g : K ⟶ L}
    (h : (DerivedCategory.Plus.homologyFunctor A 0).map f =
      (DerivedCategory.Plus.homologyFunctor A 0).map g) : f = g := by
  exact homology_injective_concentrated 0 h

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Homological (exactPlusSingle_homology)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Abstrait

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

end Abstrait

private lemma eq_comp_inv {𝒞 : Type*} [Category* 𝒞] {A B C : 𝒞} (θ : A ⟶ B) (z : B ≅ C) (m : A ⟶ C)
    (h : θ ≫ z.hom = m) : θ = m ≫ z.inv := by
  rw [← h, Category.assoc, z.hom_inv_id, Category.comp_id]

private lemma chaseD {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₄ X₅ X₆ X₇ X₈ X₉ : 𝒞}
    (lhsH : X₀ ⟶ X₂) (hc : X₀ ⟶ X₁) (hSw : X₁ ⟶ X₂) (sX : X₁ ⟶ X₀) (w : X₀ ⟶ X₄) (sY : X₂ ⟶ X₄)
    (rhsH : X₀ ⟶ X₂) (hK : X₀ ⟶ X₅) (he : X₅ ⟶ X₆) (hSz : X₆ ⟶ X₂) (sR : X₆ ⟶ X₇) (eHB : X₅ ⟶ X₈)
    (ks : X₈ ⟶ X₇) (kz : X₇ ⟶ X₄) (eHX : X₀ ⟶ X₉) (kHφ : X₉ ⟶ X₈) (kθ : X₉ ⟶ X₄)
    (hm1 : lhsH = hc ≫ hSw) (hm2 : rhsH = hK ≫ he ≫ hSz)
    (f1 : hc ≫ sX = 𝟙 _) (f2 : hSw ≫ sY = sX ≫ w) (f3 : he ≫ sR = eHB ≫ ks) (f4 : hSz ≫ sY = sR ≫ kz)
    (f5 : hK ≫ eHB = eHX ≫ kHφ) (f6 : w = eHX ≫ kθ) (f7 : kθ = (kHφ ≫ ks) ≫ kz) :
    lhsH ≫ sY = rhsH ≫ sY := by
  subst hm1 hm2 f6 f7
  simp only [Category.assoc] at f2 ⊢
  rw [f2, reassoc_of% f1, f4, reassoc_of% f3, reassoc_of% f5]

set_option backward.isDefEq.respectTransparency.types false in
/-- The degree-zero reading of the concentrated corner -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {U M Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] (ν : ℕ) :
    let E' := constantLevelComplex ℓ U ⋙ lerayShriekAb i r
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : ℕ, (L.obj ν).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
    letI : ∀ ν : ℕ, (L.obj ν).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
    let Λ := (CurveTr.Dsh ℓ U).obj ν
    (concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ)) =
    (pullPlus (shriek k)).map ((derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
        (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj ((shriek i).obj Λ)) ≫
        (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj Λ)) ≫
      (exactPlusSingleNatIso (shriek k) 0).hom.app ((smallEtalePushforward r).obj ((shriek i).obj Λ)) ≫
      (Sp _ 0).map ((shriek k).map ((higherDirectImageZeroIso r).inv.app ((shriek i).obj Λ))) := by
  intro E' L Λ
  have : ∀ x : ℕ, (L.obj x).IsLE 0 := constantFiniteLerayInput_isLE ℓ i r k
  have : ∀ x : ℕ, (L.obj x).IsGE 0 := constantFiniteLerayInput_isGE ℓ i r k
  let G := (shriek i).obj Λ
  let φ := (derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app Λ) ≫
    (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((Sp _ 0).obj G) ≫
    (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app G
  let θ := (shriekHigherNatIso i r (2 * 0)).hom.app Λ
  have hθ := WeilConjectures.Etale.thetaZero i r Λ
  have hθ' := eq_comp_inv _ ((higherDirectImageZeroIso r).app G) _ hθ
  have f7 := (congrArg (shriek k).map hθ').trans
    ((Functor.map_comp _ _ _).trans (congrArg (· ≫ _) (Functor.map_comp _ _ _)))
  have f1 := concentratedDiagramIso_homology_fac_zero L ν
  have f2 := (sH (0 : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Q)).hom.naturality
    ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫ (shriek k).map θ)
  have f3 := exactPlusSingle_homology (shriek k) 0 ((smallEtalePushforward r).obj G)
  have f4 := (sH (0 : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Q)).hom.naturality
    ((shriek k).map ((higherDirectImageZeroIso r).inv.app G))
  have f5 := (exactPlusHomologyNatIso (shriek k) 0).hom.naturality φ
  simp only [Functor.comp_map, Functor.id_map] at f2 f4 f5
  apply homology_ext_concentrated_zero
  rw [← cancel_mono ((sH (0 : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Q)).hom.app _)]
  exact chaseD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Functor.map_comp _ _ _)
    ((Functor.map_comp _ _ _).trans (congrArg _ (Functor.map_comp _ _ _))) f1 f2 f3 f4 f5 rfl f7

end WeilConjectures.Etale
end

end
