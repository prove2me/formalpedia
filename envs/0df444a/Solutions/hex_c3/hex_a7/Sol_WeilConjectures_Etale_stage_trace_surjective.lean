-- Prove2me | solution 1 for WeilConjectures.Etale.stage_trace_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T11:46:56.162663+00:00
-- url     : https://prove2.me/submissions/c706b4af-c85a-47b5-b8fb-5a8bb1ce7b15

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt
import Theorems.hex_42.hex_9f.Thm_WeilConjectures_Etale_stage_trace_surjective_of_literal
import Theorems.hex_10.hex_68.Thm_WeilConjectures_Etale_stage_literal_stalk_surjective
import Theorems.hex_e3.hex_d7.Thm_WeilConjectures_Etale_stage_algPt_polynomial

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stage_trace_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.P1Proper.ElemFib WeilConjectures.Etale.ShStalk
open WeilConjectures.Etale.TorsionColim (zmodAb)
open WeilConjectures.HigherDirectImage.Curve

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

theorem stage_chart_stalk_surjective (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K]
    [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) {A : Type} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {X M P V : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (i : X ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ 𝔸¹[A]) [IsFinite r] (pΓ : P ⟶ P1 A) [IsFinite pΓ]
    [Flat (i ≫ r)] [LocallyOfFinitePresentation (i ≫ r)] [LocallyQuasiFinite (i ≫ r)]
    [AlgebraicGeometry.Etale (i ≫ r)]
    [Flat ((i ≫ t) ≫ pΓ)] [LocallyOfFinitePresentation ((i ≫ t) ≫ pΓ)]
    (a : X ⟶ P) [IsOpenImmersion a] (f : P ⟶ Spec (.of A)) [IsProper f]
    (ha : i ≫ t = a) (hf : pΓ ≫ P1.π A = f)
    (hpP : LocallyProjective K pΓ) (hr : LocallyProjective K r) (hc : LocallyProjective K f)
    (he : ∀ y : 𝔸¹[A], topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hA : IsPullback t r pΓ (P1.ιU A))
    (hΓ : (i ≫ t) ≫ pΓ = (i ≫ r) ≫ P1.ιU A)
    (fac : a ≫ f = (i ≫ r) ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))
    (ν : ℕ) {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < (ℓ ^ (ν + 1)) → IsUnit (ζ ^ k - 1))
    (j : V ⟶ X) [AlgebraicGeometry.Etale j] [IsAffine V] (y : V)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (ρ : A →+* Ω) (z : Spec (.of Ω) ⟶ Spec (.of A))
    (hz : (𝟙 (Spec (.of Ω)) ≫ Spec.map (CommRingCat.ofHom ρ)) = z)
    (hy : (j ≫ a ≫ f) y = z default)
    (hs : ∀ w : Ω, ∃ p : Polynomial A,
      p.map (Spec.preimage z).hom ≠ 0 ∧ (p.map (Spec.preimage z).hom).eval w = 0) :
    Function.Surjective ((Scheme.pointSmallEtale z).sheafFiber.map
      ((RfShriek.higher a f 2).map (etaleAug j ((CurveTr.Lseq ℓ).obj ν)) ≫
        affineLineChartTrace ℓ K hℓ A (i ≫ r) (openFiniteModel i r)
          {P := P, j := a, p := f, fac := fac} hc ν hζ hu)) := by
  subst ha hf hz
  convert stage_literal_stalk_surjective ℓ K hℓ i t r pΓ hpP hr hc he hA hΓ fac ν hζ hu j y ρ hy hs using 5

set_option backward.isDefEq.respectTransparency.types false in

/-- Surjectivity of the chart trace at a stage, on stalks over the closed point -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀)
    {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B))
    (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) (l : I₀ s)
    [Algebra K ((RSL.Rf s).obj (op l))] [Algebra.FiniteType K ((RSL.Rf s).obj (op l))]
    (hφK : (RSL.phi s l).comp (algebraMap K B) = algebraMap K ((RSL.Rf s).obj (op l)))
    {M' : Scheme.{0}} (i' : bcW D e (RSL.phi s l) ⟶ M') (t' : M' ⟶ bcP D (RSL.phi s l))
    (r' : M' ⟶ 𝔸¹[(RSL.Rf s).obj (op l)]) (pΓ' : bcP D (RSL.phi s l) ⟶ P1 ((RSL.Rf s).obj (op l)))
    [IsOpenImmersion i'] [IsOpenImmersion t'] [IsFinite r'] [IsFinite pΓ']
    [Flat (i' ≫ r')] [LocallyOfFinitePresentation (i' ≫ r')] [LocallyQuasiFinite (i' ≫ r')]
    [AlgebraicGeometry.Etale (i' ≫ r')]
    [Flat ((i' ≫ t') ≫ pΓ')] [LocallyOfFinitePresentation ((i' ≫ t') ≫ pΓ')]
    [TopologicalSpace.NoetherianSpace (bcW D e (RSL.phi s l))]
    [IsProper (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))]
    (hpP : LocallyProjective K pΓ') (hr : LocallyProjective K r')
    (hf' : LocallyProjective K (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))))
    (he : ∀ y : 𝔸¹[(RSL.Rf s).obj (op l)], topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ 0)
    (hit : i' ≫ t' = bcE D e (RSL.phi s l))
    (hpf : pΓ' ≫ P1.π ((RSL.Rf s).obj (op l)) =
      pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))))
    (hA : IsPullback t' r' pΓ' (P1.ιU ((RSL.Rf s).obj (op l))))
    (hΓ : (i' ≫ t') ≫ pΓ' = (i' ≫ r') ≫ P1.ιU ((RSL.Rf s).obj (op l)))
    (fac' : bcE D e (RSL.phi s l) ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l))) =
      (i' ≫ r') ≫ Spec.map (CommRingCat.ofHom
        (Polynomial.C : (RSL.Rf s).obj (op l) →+* Polynomial ((RSL.Rf s).obj (op l)))))
    {ζ' : (RSL.Rf s).obj (op l)} (hζ' : ζ' ^ (ℓ ^ (ν + 1)) = 1)
    (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ' ^ k - 1))
    (E : zmodAb.{0} (ℓ ^ (ν + 1)) ≅ (WeilConjectures.PoincareDuality.CurveTr.Lseq ℓ).obj ν) :
    ∀ {V : Scheme.{0}} [IsAffine V] (g : V ⟶ bcW₀ D e j₀ (RSL.phi s l))
      [AlgebraicGeometry.Etale g] (y : V), pullback.fst j₀ _ (g y) = w₀ →
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω),
        (∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s)) →
        (g ≫ bcPi D e j₀ (RSL.phi s l)) y =
          (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom))) default →
        Function.Surjective ((Scheme.pointSmallEtale
            (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom)))).sheafFiber.map
          ((RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (RSL.phi s l)) g ν) ≫
            (RfShriek.higher (bcE D e (RSL.phi s l)) (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) 2).map ((shriekGenIso ℓ (bcJ₀ D e j₀ (RSL.phi s l)) ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso (bcJ₀ D e j₀ (RSL.phi s l))).inv ≫
                (genShriekIso (bcJ₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1)) (termObj (bcW₀ D e j₀ (RSL.phi s l)))).hom ≫
                (shriek (bcJ₀ D e j₀ (RSL.phi s l))).map (genTermIso (bcW₀ D e j₀ (RSL.phi s l)) (ℓ ^ (ν + 1))).hom ≫ etaleAug (bcJ₀ D e j₀ (RSL.phi s l)) (zmodAb (ℓ ^ (ν + 1)))) ≫
            chartTraceZ ℓ K hℓ ((RSL.Rf s).obj (op l)) (i' ≫ r') (openFiniteModel i' r') (bcE D e (RSL.phi s l))
              (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) fac' hf' ν hζ' hu' E)) := by
  intro V _ g _ y _ Ω _ _ c _ hy
  refine WeilConjectures.Etale.stage_trace_surjective_of_literal ℓ K hℓ ((RSL.Rf s).obj (op l)) (i' ≫ r') (openFiniteModel i' r') (bcE D e (RSL.phi s l))
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) fac' hf' ν hζ' hu' E (bcJ₀ D e j₀ (RSL.phi s l)) g
    (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom))) ?_
  have hy' : ((g ≫ bcJ₀ D e j₀ (RSL.phi s l)) ≫ bcE D e (RSL.phi s l) ≫
      pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) y =
      algPt (Spec (.of ((RSL.Rf s).obj (op l)))) (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom)) default)
        default := by
    rw [algPt_default, Category.assoc]
    exact hy
  exact stage_chart_stalk_surjective ℓ K hℓ i' t' r' pΓ' (bcE D e (RSL.phi s l))
    (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) hit hpf hpP hr hf' he hA hΓ fac' ν hζ' hu'
    (g ≫ bcJ₀ D e j₀ (RSL.phi s l)) y
    (Spec.preimage (algPt (Spec (.of ((RSL.Rf s).obj (op l))))
      (Spec.map (CommRingCat.ofHom (c.comp (RSL.psi s l).hom)) default))).hom _
    (by rw [Category.id_comp, CommRingCat.ofHom_hom, Spec.map_preimage]) hy' (WeilConjectures.Etale.stage_algPt_polynomial _)

end WeilConjectures.Etale
end

end
