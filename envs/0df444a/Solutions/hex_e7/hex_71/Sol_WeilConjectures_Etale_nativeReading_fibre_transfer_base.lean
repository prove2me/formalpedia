-- Prove2me | solution 1 for WeilConjectures.Etale.nativeReading_fibre_transfer_base
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:31:43.241058+00:00
-- url     : https://prove2.me/submissions/178d5b58-3fe2-400c-942c-8fa84f8b7150

import Mathlib
import Theorems.hex_c8.hex_2e.Thm_WeilConjectures_Etale_nativeCorner_fibreClass
import Theorems.hex_c9.hex_0d.Thm_WeilConjectures_Etale_sq10Exchange_chartCoeff_supportedTrace
import Theorems.hex_54.hex_b3.Thm_WeilConjectures_Etale_nativeReading_fibre_tail_read

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeReading_fibre_transfer_base`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat (supportedTrace)
open WeilConjectures.CurveTrace.Nonreduced

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

private theorem vn_dec_abs {N A₀ CX CZ CY CQ CP CS : Type*} [Category N] [Category A₀] [Category CX]
    [Category CZ] [Category CY] [Category CQ] [Category CP] [Category CS] (L : N ⥤ A₀)
    (cX : A₀ ⥤ CX) (cY : A₀ ⥤ CY) (A : CX ⥤ CZ) (B : CZ ⥤ CY) (S : CY ⥤ CP) (D : CP ⥤ CS)
    (P₁ : CX ⥤ CQ) (P₂ : CQ ⥤ CP) (G₁ G₂ : N ⥤ CS)
    (E : G₁ ⟶ (L ⋙ cX) ⋙ (A ⋙ B) ⋙ S ⋙ D) (τ : cX ⋙ A ⋙ B ⟶ cY) (aff : (L ⋙ cY) ⋙ S ⋙ D ⟶ G₂)
    (σ : A ⋙ B ⋙ S ⟶ P₁ ⋙ P₂) (ν : N)
    (φ : (P₁ ⋙ P₂).obj ((L ⋙ cX).obj ν) ⟶ (𝟭 CP).obj (S.obj ((L ⋙ cY).obj ν)))
    (hσ : σ.app ((L ⋙ cX).obj ν) ≫ φ = S.map (τ.app (L.obj ν))) :
    (E ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft L τ) (S ⋙ D) ≫ aff).app ν =
      (E.app ν ≫ D.map (σ.app ((L ⋙ cX).obj ν))) ≫ D.map φ ≫ aff.app ν := by
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Functor.comp_map]
  rw [← hσ, Functor.map_comp D]
  simp only [Category.assoc]
  try rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem vn_s_nu {X M P : Scheme.{0}} (ℓ : ℕ) [Fact ℓ.Prime] {A : Type} [CommRing A] (i : X ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A)
    [IsFinite pΓ] (hA : IsPullback t r pΓ (P1.ιU A))
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A) (ν : ℕ) :
    (sq10Exchange i t r pΓ (P1.ιU A) hA).app ((CurveTr.Dsh ℓ X).obj ν) ≫ (@id ((shriek (i ≫ t) ⋙ smallEtalePushforward pΓ).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
            (𝟭 _).obj ((shriek (P1.ιU A)).obj ((CurveTr.Dsh ℓ (𝔸¹[A])).obj ν))) ((smallEtalePushforward pΓ).map ((shriek (i ≫ t)).map
            (chartCoeff (i ≫ r) (P1.ιU A) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) ≫
          (supportedTrace (i ≫ t) pΓ).app
            ((shriek (P1.ιU A)).obj (const (𝔸¹[A]) ((CurveTr.Lseq ℓ).obj ν))))) =
      (shriek (P1.ιU A)).map ((qfTraceConst (openFiniteModel i r)).app ((CurveTr.Lseq ℓ).obj ν)) :=
  sq10Exchange_chartCoeff_supportedTrace i t r pΓ (P1.ιU A) hA hΓ ((CurveTr.Lseq ℓ).obj ν)

end WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in
open WeilConjectures WeilConjectures.Etale in

/-- The native chart trace on a fibre class reads through the transfer with supports -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {M P : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [LocallyOfFiniteType ((pΓ ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (𝔸¹[A])]
    (hpP : LocallyProjective K pΓ) (hr : LocallyProjective K r) (hc : LocallyProjective K (pΓ ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A))
    (hfac : (i ≫ t) ≫ (pΓ ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s' : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s'}) ≤ 1)
    (he : ∀ y : 𝔸¹[A], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(𝔸¹[A], ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hA : IsPullback t r pΓ (P1.ιU A))
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) (ν : ℕ) (z : (compactH (i ≫ t) 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale s).sheafFiber.map (((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t) (pΓ ≫ P1.π A) (P1.ιU A)
        (P1.π A) i r hc hπ hr hfac 1 0 ℓ hd he hY hS).hom ≫ (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst (openFiniteModel i r)))
            (RfShriek.higher (P1.ιU A) (P1.π A) (2 * 1)) ≫ (affineLineTop ℓ hℓ A).hom).app ν)
        (higherFibreClass (pΓ ≫ P1.π A) s 2 _ z) =
      (Scheme.pointSmallEtale s).sheafFiber.map
        ((affineLineTop ℓ hℓ A).hom.app ν)
        (higherFibreClass (P1.π A) s 2 _
          (compactTransfer (i ≫ t) pΓ
            ((shriek (P1.ιU A)).obj ((CurveTr.Dsh ℓ (𝔸¹[A])).obj ν))
            ((compactH (i ≫ t) 2).map
              (chartCoeff (i ≫ r) (P1.ιU A) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν)) z))) := by
  rw [WeilConjectures.Etale.vn_dec_abs (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology X) Ab.{1})
      (constantSheaf (smallEtaleSiteTopology (𝔸¹[A])) Ab.{1})
      (shriek i) (higherDirectImage r (2 * 0)) (shriek (P1.ιU A)) (higherDirectImage (P1.π A) (2 * 1))
      (shriek (i ≫ t)) (smallEtalePushforward pΓ) _ _ (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t) (pΓ ≫ P1.π A) (P1.ιU A)
        (P1.π A) i r hc hπ hr hfac 1 0 ℓ hd he hY hS).hom
      (qfTraceConst (openFiniteModel i r)) (affineLineTop ℓ hℓ A).hom (sq10Exchange i t r pΓ (P1.ιU A) hA) ν _
      (WeilConjectures.Etale.vn_s_nu ℓ i t r pΓ hA hΓ ν),
    Functor.map_comp, ConcreteCategory.comp_apply]
  refine (congrArg (fun w ↦ (ConcreteCategory.hom ((Scheme.pointSmallEtale s).sheafFiber.map
      ((higherDirectImage (P1.π A) (2 * 1)).map (@id ((shriek (i ≫ t) ⋙ smallEtalePushforward pΓ).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
            (𝟭 _).obj ((shriek (P1.ιU A)).obj ((CurveTr.Dsh ℓ (𝔸¹[A])).obj ν))) ((smallEtalePushforward pΓ).map ((shriek (i ≫ t)).map
            (chartCoeff (i ≫ r) (P1.ιU A) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) ≫
          (supportedTrace (i ≫ t) pΓ).app
            ((shriek (P1.ιU A)).obj (const (𝔸¹[A]) ((CurveTr.Lseq ℓ).obj ν))))) ≫ (affineLineTop ℓ hℓ A).hom.app ν))) w)
    (nativeCorner_fibreClass (K := K) A ℓ i t pΓ hpP r hA hc hπ hr hfac hd he hY hS ν s z)).trans ?_
  exact WeilConjectures.Etale.nativeReading_fibre_tail_read ℓ hℓ i t r pΓ hpP hr hc hπ hfac hd he hY hS hA hΓ s ν z
end

end
