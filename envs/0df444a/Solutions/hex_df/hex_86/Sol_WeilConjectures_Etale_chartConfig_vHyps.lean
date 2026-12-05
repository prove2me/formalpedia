-- Prove2me | solution 1 for WeilConjectures.Etale.chartConfig_vHyps
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:08:44.360054+00:00
-- url     : https://prove2.me/submissions/28769bf2-2135-4f1f-a05f-02c8e106ced7

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Theorems.hex_cd.hex_51.Thm_WeilConjectures_Etale_locallyProjective_of_finite_spec
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartConfig_vHyps`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open FiniteFields.Etale WeilConjectures.Etale

local notation "𝔸¹[" A "]" => Spec (CommRingCat.of (Polynomial A))

open WeilConjectures WeilConjectures.Etale in

/-- The auxiliary hypotheses of a chart hold after base change -/
theorem _root_.solution (ℓ : ℕ) {K : Type} [Field K] (hℓ : (ℓ : K) ≠ 0)
    {A C : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] [CommRing C] [Algebra K C]
    [Algebra.FiniteType K C] (φ : A →+* C) (hφ : φ.comp (algebraMap K A) = algebraMap K C)
    {P : Scheme.{0}} (pΓ : P ⟶ P1 A) (hc : LocallyProjective K (pΓ ≫ P1.π A))
    {X' M' P' : Scheme.{0}} (i' : X' ⟶ M') (t' : M' ⟶ P') (r' : M' ⟶ 𝔸¹[C]) [IsFinite r'] (pΓ' : P' ⟶ P1 C)
    [IsFinite pΓ'] [LocallyQuasiFinite (i' ≫ r')] {vP : P' ⟶ P}
    (hPf : IsPullback vP (pΓ' ≫ P1.π C) (pΓ ≫ P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hA' : IsPullback t' r' pΓ' (P1.ιU C)) :
    LocallyOfFiniteType ((pΓ' ≫ P1.π C) ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))) ∧
    LocallyOfFiniteType (P1.π C ≫ Spec.map (CommRingCat.ofHom (algebraMap K C))) ∧
    IsLocallyNoetherian (Spec (.of C)) ∧ IsLocallyNoetherian (𝔸¹[C]) ∧
    LocallyProjective K r' ∧ LocallyProjective K (pΓ' ≫ P1.π C) ∧ LocallyProjective K (P1.π C) ∧
    (i' ≫ t') ≫ (pΓ' ≫ P1.π C) = ((i' ≫ r') ≫ P1.ιU C) ≫ P1.π C ∧
    (∀ s' : Spec (.of C), topologicalKrullDim ↥((P1.ιU C ≫ P1.π C).base ⁻¹' {s'}) ≤ 1) ∧
    (∀ y : 𝔸¹[C], topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ 0) ∧
    IsUnit (ℓ : Γ(𝔸¹[C], ⊤)) ∧ IsUnit (ℓ : Γ(Spec (.of C), ⊤)) ∧
    (i' ≫ t') ≫ pΓ' = (i' ≫ r') ≫ P1.ιU C ∧
    (i' ≫ t') ≫ (pΓ' ≫ P1.π C) =
      (i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : C →+* Polynomial C)) := by
  letI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing K C
  let w := Spec.map (CommRingCat.ofHom (algebraMap K C))
  have hw : LocallyOfFiniteType w := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K C)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hwA : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hσw : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]; exact hw
  have hq : LocallyProjective K (P1.π C) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K C (Iso.refl (Spec (.of C)))
  have hr : LocallyProjective K r' := locallyProjective_of_finite_spec K (Polynomial C) r'
  have hc' : LocallyProjective K (pΓ' ≫ P1.π C) := by
    let hpb := IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom φ)) (pΓ ≫ P1.π A)
    let E := hPf.flip.isoIsPullback _ _ hpb
    have hE : E.hom ≫ pullback.fst (Spec.map (CommRingCat.ofHom φ)) (pΓ ≫ P1.π A) = pΓ' ≫ P1.π C :=
      IsPullback.isoIsPullback_hom_fst _ _ hPf.flip hpb
    rw [← hE]
    exact WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed E.hom
      (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst (Spec.map (CommRingCat.ofHom φ))
        (pΓ ≫ P1.π A) (Spec.map (CommRingCat.ofHom (algebraMap K A))) hc)
  have hΓ : (i' ≫ t') ≫ pΓ' = (i' ≫ r') ≫ P1.ιU C := by
    rw [Category.assoc, hA'.w, Category.assoc]
  have hfac : (i' ≫ t') ≫ (pΓ' ≫ P1.π C) = ((i' ≫ r') ≫ P1.ιU C) ≫ P1.π C := by
    rw [← Category.assoc, hΓ]
  have fac : (i' ≫ t') ≫ (pΓ' ≫ P1.π C) =
      (i' ≫ r') ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : C →+* Polynomial C)) := by
    rw [hfac, Category.assoc, P1.ιU_π]
  haveI : SmoothOfRelativeDimension 1 (P1.ιU C ≫ P1.π C) := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + 1) (P1.ιU C ≫ P1.π C))
  have hd (s : Spec (.of C)) :
      topologicalKrullDim ↥((P1.ιU C ≫ P1.π C).base ⁻¹' {s}) ≤ 1 := by
    by_cases h : ((P1.ιU C ≫ P1.π C).base ⁻¹' {s}).Nonempty
    · exact le_of_eq (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ 1 s h)
    · have : IsEmpty (TopologicalSpace.IrreducibleCloseds ↥((P1.ιU C ≫ P1.π C).base ⁻¹' {s})) :=
        ⟨fun T ↦ by
          obtain ⟨x, _⟩ := T.isIrreducible'.nonempty
          exact h ⟨x.val, x.property⟩⟩
      rw [topologicalKrullDim, Order.krullDim_eq_bot]
      exact bot_le
  have he (y : 𝔸¹[C]) : topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ 0 := by
    have hdis := (i' ≫ r').isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((i' ≫ r').base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hY : IsUnit (ℓ : Γ(𝔸¹[C], ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (Polynomial.C : C →+* Polynomial C)) ≫ w) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of C), ⊤)) := isUnit_natCast w ℓ hℓ
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hr, hc', hq, hfac, hd, he, hY, hS, hΓ, fac⟩
end

end
