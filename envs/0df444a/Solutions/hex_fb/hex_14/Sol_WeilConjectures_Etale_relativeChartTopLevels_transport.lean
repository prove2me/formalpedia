-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartTopLevels_transport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:46.211786+00:00
-- url     : https://prove2.me/submissions/88bcf88e-e213-4da9-8796-bb1495da117b

import Mathlib
import Definitions.hex_8e.hex_f8.Def_WeilConjectures_Etale_RelativeChartTopLevelsHeavy
import Theorems.hex_71.hex_04.Thm_WeilConjectures_Etale_chartComposite_baseChange_of_top
import Theorems.hex_9b.hex_a9.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_transport_baseChange
import Theorems.hex_12.hex_41.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_transport_baseChange_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartTopLevels_transport`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

private theorem tr_faithful {S : Scheme.{0}} (v : S ⟶ S) (hv : v = 𝟙 S) {F G : SmallEtaleAbelianSheaf S}
    (f g : F ⟶ G) (h : (smallEtalePullback v).map f = (smallEtalePullback v).map g) : f = g := by
  subst hv
  have hf := (smallEtalePullbackId S).hom.naturality f
  have hg := (smallEtalePullbackId S).hom.naturality g
  rw [h] at hf
  exact (cancel_epi _).mp (hf.symm.trans hg)

set_option backward.isDefEq.respectTransparency.types false in

/-- Transport of the relative chart trace along an isomorphism of the target -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ (Spec (.of (MvPolynomial (Fin d) A))))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))) (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))) (hc : LocallyProjective K c.p)
    {Y'' : Scheme.{0}} (e : Y'' ≅ (Spec (.of (MvPolynomial (Fin d) A)))) [IsLocallyNoetherian Y''] [IsLocallyNoetherian (Spec (.of A))]
    [Flat (u ≫ e.inv)] [LocallyOfFinitePresentation (u ≫ e.inv)] [IsFinite (a.p ≫ e.inv)]
    (ha' : LocallyProjective K (a.p ≫ e.inv))
    [LocallyOfFiniteType (c.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))))] [LocallyOfFiniteType (C.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))))]
    (hfac : c.j ≫ c.p = ((a.j ≫ (a.p ≫ e.inv)) ≫ (e.hom ≫ C.j)) ≫ C.p)
    (hdim : ∀ s : Spec (.of A), topologicalKrullDim ↥(((e.hom ≫ C.j) ≫ C.p).base ⁻¹' {s}) ≤ d)
    (hdim₀ : ∀ y : Y'', topologicalKrullDim ↥((a.j ≫ (a.p ≫ e.inv)).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Y'', ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) :
    relativeChartTopLevels ℓ hℓ A d u a ha C hC c hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p (e.hom ≫ C.j) C.p a.j (a.p ≫ e.inv) hc hC ha' hfac d 0 ℓ
          hdim hdim₀ hY hS :
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * d) ≅
            CurveTr.Dsh ℓ X ⋙ RfShriek.higher a.j (a.p ≫ e.inv) 0 ⋙
              RfShriek.higher (e.hom ≫ C.j) C.p (2 * d)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst (f := u ≫ e.inv) ⟨a.P, a.j, a.p ≫ e.inv, by rw [← Category.assoc, a.fac]⟩))
          (RfShriek.higher (e.hom ≫ C.j) C.p (2 * d)) ≫
        (higherShriekConstSourceIso ℓ e C.j C.p (2 * d) ≪≫ relativeAffineSpaceTop ℓ hℓ A d C hC).hom) := by
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  letI : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A))) := inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A))))
  have hι : (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) = 𝟙 (Spec (.of A)) := Spec.map_id _
  have h₁ : (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) := Category.id_comp _
  have hC₁ : modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁ = C := by
    cases C
    simp only [modelPrecomp, Iso.refl_hom, Category.id_comp]
  have key : ∀ (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))) (_ : C' = C) (hC' : LocallyProjective K C'.p),
      relativeChartTopLevels ℓ hℓ A d u a ha C' hC' c hc = relativeChartTopLevels ℓ hℓ A d u a ha C hC c hc := by
    rintro _ rfl _; rfl
  rw [← key _ hC₁ hC]
  haveI : LocallyOfFiniteType ((modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A)))) :=
    inferInstanceAs (LocallyOfFiniteType (C.p ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A)))))
  have hsm : SmoothOfRelativeDimension d ((modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j ≫
      (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p) :=
    (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).fac.symm ▸ relativePolynomial_smooth A d
  have hdim₁ (s : Spec (.of A)) : topologicalKrullDim ↥(((modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j ≫
      (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p).base ⁻¹' {s}) ≤ d :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le _ d s
  have hfin : LocallyQuasiFinite (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
  have hdim₀₁ (y : (Spec (.of (MvPolynomial (Fin d) A)))) : topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a.j ≫ a.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ a.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hfac₁ : c.j ≫ c.p = ((a.j ≫ a.p) ≫ (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j) ≫
      (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p := by
    rw [c.fac, a.fac, Category.assoc, (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).fac]
  have hY₁ : IsUnit (ℓ : Γ((Spec (.of (MvPolynomial (Fin d) A))), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A)))) ℓ hℓ
  have hLHS : relativeChartTopLevels ℓ hℓ A d u a ha (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁) hC c hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j
          (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p a.j a.p hc hC ha hfac₁ d 0 ℓ hdim₁ hdim₀₁ hY₁ hS :
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * d) ≅
            CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ RfShriek.higher (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j
              (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p (2 * d)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a))
          (RfShriek.higher (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p (2 * d)) ≫
        (relativeAffineSpaceTop ℓ hℓ A d (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁) hC).hom) := rfl
  rw [hLHS]

  have hJa : IsPullback (𝟙 X) a.j a.j (𝟙 a.P) := IsPullback.id_horiz a.j
  have hPa : IsPullback (𝟙 a.P) (a.p ≫ e.inv) a.p e.hom := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hK : IsPullback e.hom (e.hom ≫ C.j) (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j (𝟙 C.P) :=
    @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ _ (IsIso.id _) ⟨by simp [modelPrecomp]⟩
  have hQ : IsPullback (𝟙 C.P) C.p (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) := by
    rw [hι]; exact IsPullback.id_horiz C.p
  have hJ : IsPullback (𝟙 X) c.j c.j (𝟙 c.P) := IsPullback.id_horiz c.j
  have hP : IsPullback (𝟙 c.P) c.p c.p (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) := by
    rw [hι]; exact IsPullback.id_horiz c.p
  have hPa' : IsPullback (𝟙 a.P) (a.p ≫ e.inv) (a.p ≫ e.inv) (𝟙 Y'') := IsPullback.id_horiz _
  have hK' : IsPullback (𝟙 Y'') (e.hom ≫ C.j) (e.hom ≫ C.j) (𝟙 C.P) := IsPullback.id_horiz _
  have hQ' : IsPullback (𝟙 C.P) C.p C.p (Spec.map (CommRingCat.ofHom (AlgHom.id K A).toRingHom)) := by
    rw [hι]; exact IsPullback.id_horiz C.p
  refine NatTrans.ext (funext fun ν => ?_)
  have hA := chartComposite_baseChange_of_top ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A))) (Spec.map (CommRingCat.ofHom (algebraMap K A))) a ha c.j c.p hc
    (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).j (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁).p hC
    (u' := u ≫ e.inv) ⟨a.P, a.j, a.p ≫ e.inv, by rw [← Category.assoc, a.fac]⟩ ha' c.j c.p hc (e.hom ≫ C.j) C.p hC hfac₁ hfac d hdim₁ hdim hdim₀₁ hdim₀ hY₁ hY hS hS
    hJa hPa hK hQ hJ hP (relativeAffineSpaceTop ℓ hℓ A d (modelPrecomp C (Iso.refl (Spec (.of (MvPolynomial (Fin d) A)))) h₁) hC)
    (higherShriekConstSourceIso ℓ e C.j C.p (2 * d) ≪≫ relativeAffineSpaceTop ℓ hℓ A d C hC) ν
    (relativeAffineSpaceTop_transport_baseChange ℓ hℓ A d C hC e h₁ hK hQ ν)
  have hB := chartComposite_baseChange_of_top ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A))) (Spec.map (CommRingCat.ofHom (algebraMap K A))) (u := u ≫ e.inv) ⟨a.P, a.j, a.p ≫ e.inv, by rw [← Category.assoc, a.fac]⟩ ha' c.j c.p hc
    (e.hom ≫ C.j) C.p hC (u' := u ≫ e.inv) ⟨a.P, a.j, a.p ≫ e.inv, by rw [← Category.assoc, a.fac]⟩ ha' c.j c.p hc (e.hom ≫ C.j) C.p hC hfac hfac d hdim hdim
    hdim₀ hdim₀ hY hY hS hS hJa hPa' hK' hQ' hJ hP
    (higherShriekConstSourceIso ℓ e C.j C.p (2 * d) ≪≫ relativeAffineSpaceTop ℓ hℓ A d C hC)
    (higherShriekConstSourceIso ℓ e C.j C.p (2 * d) ≪≫ relativeAffineSpaceTop ℓ hℓ A d C hC) ν
    (relativeAffineSpaceTop_transport_baseChange_id ℓ hℓ A d C hC e hK' hQ' ν)
  have hAB := hA.trans hB.symm
  have hκ := (cancel_mono _).mp hAB
  exact tr_faithful _ hι _ _ hκ

end WeilConjectures.Etale
end

end
