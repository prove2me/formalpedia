-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_fibre_native_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:31:42.032349+00:00
-- url     : https://prove2.me/submissions/5c6e84b4-de1f-480c-ae59-cd11fb23188a

import Mathlib
import Theorems.hex_c8.hex_2e.Thm_WeilConjectures_Etale_nativeCorner_fibreClass
import Theorems.hex_c9.hex_0d.Thm_WeilConjectures_Etale_sq10Exchange_chartCoeff_supportedTrace
import Theorems.hex_c3.hex_76.Thm_WeilConjectures_Etale_chartLineAt_fibre_tail_read
import Theorems.hex_91.hex_a0.Thm_WeilConjectures_Etale_locallyProjective_of_finite_to_P1

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_fibre_native_read`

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

namespace WeilConjectures.Etale

local notation "𝔸¹[" K "]" => Spec (CommRingCat.of (@Polynomial K (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K)))))

set_option backward.isDefEq.respectTransparency.types false in

private theorem rr_dec_abs {N A₀ CX CZ CY CQ CP CS : Type*} [Category N] [Category A₀] [Category CX]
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

private theorem rr_s_nu {X M P : Scheme.{0}} (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] (i : X ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ 𝔸¹[K]) [IsFinite r] (pΓ : P ⟶ P1 K)
    [IsFinite pΓ] (hA : IsPullback t r pΓ (P1.ιU K))
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)]
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU K) (ν : ℕ) :
    (sq10Exchange i t r pΓ (P1.ιU K) hA).app ((CurveTr.Dsh ℓ X).obj ν) ≫ (@id ((shriek (i ≫ t) ⋙ smallEtalePushforward pΓ).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
            (𝟭 _).obj ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (𝔸¹[K])).obj ν))) ((smallEtalePushforward pΓ).map ((shriek (i ≫ t)).map
            (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) ≫
          (supportedTrace (i ≫ t) pΓ).app
            ((shriek (P1.ιU K)).obj (const (𝔸¹[K]) ((CurveTr.Lseq ℓ).obj ν))))) =
      (shriek (P1.ιU K)).map ((qfTraceConst (openFiniteModel i r)).app ((CurveTr.Lseq ℓ).obj ν)) :=
  sq10Exchange_chartCoeff_supportedTrace i t r pΓ (P1.ιU K) hA hΓ ((CurveTr.Lseq ℓ).obj ν)

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre reading of the line chart trace in native form -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {M P : Scheme.{0}}
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[K]) [IsFinite r] (pΓ : P ⟶ P1 K) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K))) _)))]
    [IsLocallyNoetherian (𝔸¹[K])]
    (hr : LocallyProjective K r) (hc : LocallyProjective K (pΓ ≫ P1.π K)) (hπ : LocallyProjective K (P1.π K))
    (hfac : (i ≫ t) ≫ (pΓ ≫ P1.π K) = ((i ≫ r) ≫ P1.ιU K) ≫ P1.π K)
    (hd : ∀ s : Spec (.of K), topologicalKrullDim ↥((P1.ιU K ≫ P1.π K).base ⁻¹' {s}) ≤ 1)
    (he : ∀ y : 𝔸¹[K], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(𝔸¹[K], ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤)))
    (hA : IsPullback t r pΓ (P1.ιU K))
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU K) (ν : ℕ) (z : (compactH (i ≫ t) 2).obj ((CurveTr.Dsh ℓ X).obj ν)) :
    (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map (((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K))) _))) (i ≫ t) (pΓ ≫ P1.π K) (P1.ιU K)
        (P1.π K) i r hc hπ hr hfac 1 0 ℓ hd he hY hS).hom ≫ (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst (openFiniteModel i r)))
            (RfShriek.higher (P1.ιU K) (P1.π K) (2 * 1)) ≫ (affineLineTop ℓ hℓ K).hom).app ν)
        (higherFibreClass (pΓ ≫ P1.π K) (𝟙 (Spec (.of K))) 2 _ z) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _
          (compactTransfer (i ≫ t) pΓ
            ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (𝔸¹[K])).obj ν))
            ((compactH (i ≫ t) 2).map
              (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν)) z))) := by
  have hpP : LocallyProjective K pΓ := WeilConjectures.Etale.locallyProjective_of_finite_to_P1 pΓ
  rw [rr_dec_abs (CurveTr.Lseq ℓ) (constantSheaf (smallEtaleSiteTopology X) Ab.{1})
      (constantSheaf (smallEtaleSiteTopology (𝔸¹[K])) Ab.{1})
      (shriek i) (higherDirectImage r (2 * 0)) (shriek (P1.ιU K)) (higherDirectImage (P1.π K) (2 * 1))
      (shriek (i ≫ t)) (smallEtalePushforward pΓ) _ _ (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (@algebraMap K K _ (@CommSemiring.toSemiring K (CommRing.toCommSemiring (α := K))) _))) (i ≫ t) (pΓ ≫ P1.π K) (P1.ιU K)
        (P1.π K) i r hc hπ hr hfac 1 0 ℓ hd he hY hS).hom
      (qfTraceConst (openFiniteModel i r)) (affineLineTop ℓ hℓ K).hom (sq10Exchange i t r pΓ (P1.ιU K) hA) ν _
      (rr_s_nu ℓ i t r pΓ hA hΓ ν),
    Functor.map_comp, ConcreteCategory.comp_apply]
  refine (congrArg (fun w ↦ (ConcreteCategory.hom ((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
      ((higherDirectImage (P1.π K) (2 * 1)).map (@id ((shriek (i ≫ t) ⋙ smallEtalePushforward pΓ).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
            (𝟭 _).obj ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (𝔸¹[K])).obj ν))) ((smallEtalePushforward pΓ).map ((shriek (i ≫ t)).map
            (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) ≫
          (supportedTrace (i ≫ t) pΓ).app
            ((shriek (P1.ιU K)).obj (const (𝔸¹[K]) ((CurveTr.Lseq ℓ).obj ν))))) ≫ (affineLineTop ℓ hℓ K).hom.app ν))) w)
    (nativeCorner_fibreClass (K := K) K ℓ i t pΓ hpP r hA hc hπ hr hfac hd he hY hS ν (𝟙 (Spec (.of K))) z)).trans ?_
  exact WeilConjectures.Etale.chartLineAt_fibre_tail_read ℓ hℓ i t r pΓ hr hc hπ hfac hd he hY hS hA hΓ ν z

end WeilConjectures.Etale
end

end
