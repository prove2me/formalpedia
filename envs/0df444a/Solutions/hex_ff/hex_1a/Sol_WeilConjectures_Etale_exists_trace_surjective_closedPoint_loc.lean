-- Prove2me | solution 1 for WeilConjectures.Etale.exists_trace_surjective_closedPoint_loc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T11:51:37.245475+00:00
-- url     : https://prove2.me/submissions/7f125b3e-15df-4756-849a-d7f75750fbce

import Mathlib
import Theorems.hex_ce.hex_eb.Thm_WeilConjectures_Etale_affineLineChartTrace_baseChange_bc
import Theorems.hex_d1.hex_69.Thm_WeilConjectures_Etale_chartConfig_bc
import Theorems.hex_c3.hex_a7.Thm_WeilConjectures_Etale_stage_trace_surjective
import Theorems.hex_da.hex_34.Thm_WeilConjectures_Etale_trace_surjective_closedPoint_of_stages

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_trace_surjective_closedPoint_loc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine
open WeilConjectures.PoincareDuality.AcycLocal (piA1)
open WeilConjectures.TraceFormula.Additivity (LocallyProjective PN)
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.ShStalk
open WeilConjectures.Etale.TorsionColim (zmodAb)

namespace WeilConjectures.Etale

namespace RSloc

abbrev stageAlg (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B] {Ω₀ : Type} [Field Ω₀]
    [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (l : I₀ s) :
    Algebra K ((RSL.Rf s).obj (op l)) :=
  ((RSL.phi s l).comp (algebraMap K B)).toAlgebra

theorem stage_finiteType (K : Type) [Field K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (l : I₀ s) :
    @Algebra.FiniteType K ((RSL.Rf s).obj (op l)) _ _ (stageAlg K s l) := by
  change RingHom.FiniteType ((RSL.phi s l).comp (algebraMap K B))
  refine RingHom.FiniteType.comp ?_ (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsAffine ((J₀ s).obj l).1.left := ((WeilConjectures.Etale.ShStalk.incl s).obj l).2
  have : IsAffine ((𝟭 Scheme).obj ((J₀ s).obj l).1.left) := ((WeilConjectures.Etale.ShStalk.incl s).obj l).2
  have : IsAffine ((Functor.fromPUnit (Spec (.of B))).obj ((J₀ s).obj l).1.right) :=
    inferInstanceAs (IsAffine (Spec (.of B)))
  have : AlgebraicGeometry.Etale ((J₀ s).obj l).1.hom := ((J₀ s).obj l).1.prop
  have h1 : RingHom.FiniteType (((J₀ s).obj l).1.hom.appTop).hom :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) _ inferInstance
  have h2 : RingHom.FiniteType ((Scheme.ΓSpecIso (.of B)).inv).hom :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  exact h1.comp h2

theorem locallyProjective_finite_P1 {K : Type} [Field K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] {P : Scheme.{0}} (p : P ⟶ P1 B) [IsFinite p] : LocallyProjective K p := by
  intro s
  have : Algebra.FiniteType K (Polynomial B) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  obtain ⟨A, _, _, _, u, hu, hs⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
      (_ : Algebra.FiniteType K A) (u : Spec (.of A) ⟶ P1 B), IsOpenImmersion u ∧ s ∈ Set.range u := by
    rcases P1.mem_range B s with hs | hs
    · exact ⟨Polynomial B, inferInstance, inferInstance, inferInstance, P1.ιU B, inferInstance, hs⟩
    · exact ⟨Polynomial B, inferInstance, inferInstance, inferInstance, P1.ιV B, inferInstance, hs⟩
  let v := pullback.fst u p
  have : IsFinite v := inferInstanceAs (IsFinite (pullback.fst u p))
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsIso (PN.toSpec A 0) := by rw [PN.toSpec_eq_π]; infer_instance
  obtain ⟨m, i, hi, hv⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of A))) v 0 (inv (PN.toSpec A 0)) (IsIso.inv_hom_id _)
  exact ⟨A, inferInstance, inferInstance, inferInstance, u, hu, m, i, hi, hs,
    hv.trans (Category.comp_id v)⟩

end RSloc

set_option backward.isDefEq.respectTransparency.types false in

/-- A trace on the degree-two generator, surjective at the closed point (local form) -/
theorem _root_.solution (ℓ : ℕ)
    [Fact ℓ.Prime] (K : Type) [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B)) (D : ElemFibData B) {W : Scheme.{0}}
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W] (u : W ⟶ Spec (.of (Polynomial B)))
    [AlgebraicGeometry.Etale u] (hu : e ≫ D.f = u ≫ piA1 B) (hπ : e ≫ D.π = u ≫ P1.ιU B)
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [AlgebraicGeometry.Etale j₀] [IsAffine W₀] (w₀ : W₀)
    (hw₀ : IsClosed ({w₀} : Set W₀)) {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (hws : (j₀ ≫ e ≫ D.f) w₀ = s default) (ν : ℕ) :
    ∃ τ : (bcHigher D e (algebraMap B (OSh s)) 2).obj
        (shriekGen ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) ν) ⟶
        const (Spec (OSh s)) (Lam.{0} ℓ ν),
      ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (c : OSh s →+* Ω)
        (_ : ∀ r : OSh s, c r = 0 ↔ r ∈ IsLocalRing.maximalIdeal (OSh s))
        {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) [AlgebraicGeometry.Etale j]
        [IsAffine U] (y : U), pullback.fst j₀ _ (j y) = w₀ →
        Function.Surjective ((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom c))).sheafFiber.map
          ((bcHigher D e (algebraMap B (OSh s)) 2).map
            (shriekGenMap ℓ (bcJ₀ D e j₀ (algebraMap B (OSh s))) j ν) ≫ τ)) := by

  haveI : IsProper D.f := by rw [← D.fac]; infer_instance
  haveI : Nontrivial B := (s default).nontrivial
  have hℓK : (ℓ : K) ≠ 0 := by
    intro h
    have : (ℓ : B) = 0 := by rw [← map_natCast (algebraMap K B), h, map_zero]
    exact not_isUnit_zero (this ▸ hℓ)
  haveI : NeZero ((ℓ ^ (ν + 1) : ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓK⟩
  obtain ⟨ζK, hζK⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (ℓ ^ (ν + 1))
  have hζ : (algebraMap K B ζK) ^ (ℓ ^ (ν + 1)) = 1 := by rw [← map_pow, hζK.pow_eq_one, map_one]
  have hunit : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit ((algebraMap K B ζK) ^ k - 1) := by
    intro k hk hk'
    have : ζK ^ k - 1 ≠ 0 := sub_ne_zero.2 (hζK.pow_ne_one_of_pos_of_lt hk.ne' hk')
    have h := (isUnit_iff_ne_zero.2 this).map (algebraMap K B)
    rwa [map_sub, map_pow, map_one] at h
  have hunit' (l : I₀ s) : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) →
      IsUnit ((RSL.phi s l (algebraMap K B ζK)) ^ k - 1) := by
    intro k hk hk'
    have h := (hunit k hk hk').map (RSL.phi s l)
    rwa [map_sub, map_pow, map_one] at h
  have hζ' (l : I₀ s) : (RSL.phi s l (algebraMap K B ζK)) ^ (ℓ ^ (ν + 1)) = 1 := by
    rw [← map_pow, hζ, map_one]
  let E : zmodAb.{0} (ℓ ^ (ν + 1)) ≅ (WeilConjectures.PoincareDuality.CurveTr.Lseq ℓ).obj ν := Iso.refl _

  let i : W ⟶ pullback D.π (P1.ιU B) := pullback.lift e u hπ
  have hiT : i ≫ pullback.fst D.π (P1.ιU B) = e := pullback.lift_fst _ _ _
  have hiR : i ≫ pullback.snd D.π (P1.ιU B) = u := pullback.lift_snd _ _ _
  haveI : IsFinite D.π := D.isFinite_π
  haveI : IsFinite (pullback.snd D.π (P1.ιU B)) := inferInstance
  haveI : IsOpenImmersion i := by
    have : IsOpenImmersion (i ≫ pullback.fst D.π (P1.ιU B)) := by rw [hiT]; infer_instance
    exact IsOpenImmersion.of_comp i (pullback.fst D.π (P1.ιU B))
  let c : Model u := { P := pullback D.π (P1.ιU B), j := i, p := pullback.snd D.π (P1.ιU B), fac := hiR }
  have hfac : e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) := hu
  have hf : LocallyProjective K D.f := locallyProjective_elemFib K D
  have hpP : LocallyProjective K D.π := RSloc.locallyProjective_finite_P1 D.π
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  haveI : IsLocallyNoetherian D.X := LocallyOfFiniteType.isLocallyNoetherian D.f
  haveI : CompactSpace ↥D.X := QuasiCompact.compactSpace_of_compactSpace D.f
  haveI : IsNoetherian D.X := {}
  haveI : TopologicalSpace.NoetherianSpace W := e.isOpenEmbedding.isInducing.noetherianSpace

  have hcf (l : I₀ s) := by
    letI := RSloc.stageAlg K s l
    haveI := RSloc.stage_finiteType K s l
    exact chartConfig_bc (K := K) (RSL.phi s l) rfl D e u hu hπ hpP hf
  choose M' i' t' r' pΓ' vM uA g' hoi hot hfr hfp hfl hlfp hlqf hfl2 hlfp2 hnoe hprop hlpP hlpr hlpf he
    hit hpf hA hΓ fac' hvX hvM hJ hP using hcf
  refine trace_surjective_closedPoint_of_stages ℓ D e j₀ w₀ s hws ν
    (chartTraceZ ℓ K hℓK B u c e D.f hfac hf ν hζ hunit E)
    (fun l => by
      letI := RSloc.stageAlg K s l
      haveI := RSloc.stage_finiteType K s l
      haveI := hnoe l; haveI := hfl l; haveI := hlfp l; haveI := hfr l; haveI := hprop l
      haveI := hoi l
      exact chartTraceZ ℓ K hℓK _ (i' l ≫ r' l) (openFiniteModel (i' l) (r' l)) (bcE D e (RSL.phi s l))
        (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s l)))) (fac' l) (hlpf l) ν (hζ' l)
        (hunit' l) E) ?_ ?_
  · intro l
    letI := RSloc.stageAlg K s l
    haveI := RSloc.stage_finiteType K s l
    haveI := hnoe l; haveI := hfl l; haveI := hlfp l; haveI := hfr l; haveI := hprop l
    haveI := hoi l
    exact affineLineChartTrace_baseChange_bc ℓ K hℓK (RSL.phi s l) D e u c hfac hf (i' l ≫ r' l)
      (openFiniteModel (i' l) (r' l)) (fac' l) (hlpf l) (hvX l) (hvM l) (hJ l) (hP l) ν hζ hunit (hζ' l)
      (hunit' l) rfl E
  · intro l V _ g _ y hy Ω _ _ c' hc' hyc
    letI := RSloc.stageAlg K s l
    haveI := RSloc.stage_finiteType K s l
    haveI := hoi l; haveI := hot l; haveI := hfr l; haveI := hfp l
    haveI := hfl l; haveI := hlfp l; haveI := hlqf l; haveI := hfl2 l; haveI := hlfp2 l
    haveI := hnoe l; haveI := hprop l
    haveI : AlgebraicGeometry.Etale (i' l ≫ r' l) :=
      MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
        ((hvX l).paste_vert (hvM l)) (by rw [hiR]; infer_instance)
    exact stage_trace_surjective ℓ K hℓK D e j₀ w₀ s hws ν l rfl (i' l) (t' l) (r' l) (pΓ' l)
      (hlpP l) (hlpr l) (hlpf l) (he l) (hit l) (hpf l) (hA l) (hΓ l) (fac' l) (hζ' l) (hunit' l) E
      g y hy c' hc' hyc

end WeilConjectures.Etale
end

end
