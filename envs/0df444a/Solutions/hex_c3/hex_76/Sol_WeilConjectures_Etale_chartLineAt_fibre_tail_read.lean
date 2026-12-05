-- Prove2me | solution 1 for WeilConjectures.Etale.chartLineAt_fibre_tail_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:42.764172+00:00
-- url     : https://prove2.me/submissions/0fbcee5f-c4fd-4f8e-a3fe-164d3514601c

import Mathlib
import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_4b.hex_87.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineTopLevelsHeavy2
import Theorems.hex_fa.hex_cf.Thm_WeilConjectures_PoincareDuality_FinPush_mapExactFunctor_natTrans
import Theorems.hex_b5.hex_77.Thm_WeilConjectures_CurveTrace_Nonreduced_higherFibreClass_naturality
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartLineAt_fibre_tail_read`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FinPush

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Gen

universe w w' u u' v v'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F F' : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']

theorem mapExactFunctor_id [EnoughInjectives C] {X Y : C} {n : ℕ} (x : Ext X Y n) :
    x.mapExactFunctor (𝟭 C) = x := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 x
    rw [Ext.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨x', rfl⟩ := ExtMap.exists_comp_extClass x
    rw [Ext.mapExactFunctor_comp, ih x', Ext.mapExactFunctor_extClass]
    rfl

end Gen

section HFin

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

lemma HFinite_comp {A B : SmallEtaleAbelianSheaf Y} {r s n : ℕ}
    (w : SmallEtaleCohomology X ((smallEtalePushforward f).obj A) r) (v : Ext A B s)
    (h : r + s = n) :
    HFinite f B n (w.comp (v.mapExactFunctor (smallEtalePushforward f)) h) =
      (HFinite f A r w).comp v h := by
  simp only [HFinite, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply]
  rw [Ext.mapExactFunctor_comp, ← ExtMap.mapExactFunctor_comp_functor,
    Ext.comp_assoc_of_third_deg_zero,
    mapExactFunctor_natTrans _ _ (smallEtalePullbackPushforwardAdjunction f).counit v,
    mapExactFunctor_id, ← Ext.comp_assoc_of_second_deg_zero]
  exact (Ext.comp_assoc _ _ v (zero_add r) h (by omega)).symm

end HFin

end WeilConjectures.PoincareDuality.FinPush
end

end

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

private theorem rr_HFiniteEquiv_symm_natural {P Q : Scheme.{0}} (p : P ⟶ Q) [IsFinite p]
    {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G) (n : ℕ) (z : F.H n) :
    Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z) =
      (HFiniteEquiv p G n).symm (Sheaf.H.map ψ n z) := by
  apply (HFiniteEquiv p G n).injective
  rw [AddEquiv.apply_symm_apply]
  change HFinite p G n (Sheaf.H.map ((smallEtalePushforward p).map ψ) n ((HFiniteEquiv p F n).symm z)) = _
  rw [Sheaf.H.map_apply, Sheaf.H.map_apply, ← Abelian.Ext.mapExactFunctor_mk₀, FinPush.HFinite_comp]
  have hz : HFinite p F n ((HFiniteEquiv p F n).symm z) = z := (HFiniteEquiv p F n).apply_symm_apply z
  rw [hz]

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre reading of the tail $R^2\pi_*(\varphi)$ followed by the trace of the line -/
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
    (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((higherDirectImage (P1.π K) (2 * 1)).map (@id ((shriek (i ≫ t) ⋙ smallEtalePushforward pΓ).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶
            (𝟭 _).obj ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (𝔸¹[K])).obj ν))) ((smallEtalePushforward pΓ).map ((shriek (i ≫ t)).map
            (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) ≫
          (supportedTrace (i ≫ t) pΓ).app
            ((shriek (P1.ιU K)).obj (const (𝔸¹[K]) ((CurveTr.Lseq ℓ).obj ν))))) ≫ (affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _ ((HFiniteEquiv pΓ ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ X).obj ν)) 2).symm z)) =
      (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
        ((affineLineTop ℓ hℓ K).hom.app ν)
        (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _
          (compactTransfer (i ≫ t) pΓ
            ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (𝔸¹[K])).obj ν))
            ((compactH (i ≫ t) 2).map
              (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν)) z))) := by
  have h2 := higherFibreClass_naturality (P1.π K) (𝟙 (Spec (.of K))) 2 ((smallEtalePushforward pΓ).map ((shriek (i ≫ t)).map
            (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) ≫
          (supportedTrace (i ≫ t) pΓ).app
            ((shriek (P1.ιU K)).obj (const (𝔸¹[K]) ((CurveTr.Lseq ℓ).obj ν)))) ((HFiniteEquiv pΓ ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ X).obj ν)) 2).symm z)
  have h3 : Sheaf.H.map ((smallEtalePushforward pΓ).map ((shriek (i ≫ t)).map
            (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) ≫
          (supportedTrace (i ≫ t) pΓ).app
            ((shriek (P1.ιU K)).obj (const (𝔸¹[K]) ((CurveTr.Lseq ℓ).obj ν)))) 2 ((HFiniteEquiv pΓ ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ X).obj ν)) 2).symm z) =
      compactTransfer (i ≫ t) pΓ
        ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (𝔸¹[K])).obj ν))
        ((compactH (i ≫ t) 2).map
          (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν)) z) := by
    rw [Sheaf.H.map_comp_apply]
    exact congrArg (Sheaf.H.map ((supportedTrace (i ≫ t) pΓ).app
        ((shriek (P1.ιU K)).obj ((CurveTr.Dsh ℓ (𝔸¹[K])).obj ν))) 2)
      (rr_HFiniteEquiv_symm_natural pΓ ((shriek (i ≫ t)).map
        (chartCoeff (i ≫ r) (P1.ιU K) (i ≫ t) pΓ hΓ ((CurveTr.Lseq ℓ).obj ν))) 2 z)
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  exact congrArg (ConcreteCategory.hom ((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber.map
      ((affineLineTop ℓ hℓ K).hom.app ν)))
    (h2.trans (congrArg (higherFibreClass (P1.π K) (𝟙 (Spec (.of K))) 2 _) h3))

end WeilConjectures.Etale
end

end
