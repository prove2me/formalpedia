-- Prove2me | solution 1 for GlobalTheory.exists_opens_etale_of_unique_classical_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:10:14.286364+00:00
-- url     : https://prove2.me/submissions/ad6b5b0b-b020-4fcf-88c4-b74ea563618f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FormallyUnramifiedOfCompOfEtaleOfSurjective
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_d5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOpensEtaleOfUniqueClassicalPoints
import Theorems.hex_48.hex_70.Thm_GlobalTheory_exists_etale_int_surjective_of_finite_field
import Theorems.hex_12.hex_7e.Thm_GlobalTheory_exists_factor_of_lift_fromSpecResidueField
import Theorems.hex_7e.hex_73.Thm_GlobalTheory_exists_opens_etale_of_finite_etale_localisation
import Theorems.hex_c0.hex_de.Thm_GlobalTheory_jacobson_closedPoints_tools_int
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
set_option backward.isDefEq.respectTransparency false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π], ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X → ∀ (W : Scheme.{0}) [IsIntegral W] (u : W ⟶ X) [LocallyOfFiniteType u] [IsSeparated u] [IsDominant u] (w : W) (U : W.Opens), IsClosed ({w} : Set W) → u.QuasiFiniteAt w → (U : Set W).Nonempty → (∀ (p : ℕ) [Fact p.Prime] (a a' : Sp (OO p) ⟶ W), a ≫ u = a' ≫ u → a (cPt p) = w → spMap (IsLocalRing.residue (OO p)) ≫ a = spMap (IsLocalRing.residue (OO p)) ≫ a' → Set.range (gPt p ≫ a) ⊆ U → Set.range (gPt p ≫ a') ⊆ U → a = a') → ∃ V : W.Opens, w ∈ V ∧ Etale (V.ι ≫ u) := by
  intro X _ π _ _ hN W _ u _ _ _ w U hw hqf hU huniq

  let Q : W.Opens := u.quasiFiniteLocus
  let w₀ : Q := ⟨w, hqf⟩
  let u₀ : Q.toScheme ⟶ X := Q.ι ≫ u
  have hw₀ : IsClosed ({w₀} : Set Q) := by
    have := hw.preimage Q.ι.continuous
    convert this using 1
    ext z
    exact Subtype.ext_iff

  have : Finite (Q.toScheme.residueField w₀) :=
    (jacobson_closedPoints_tools_int Q (u₀ ≫ π)).2.1 w₀ hw₀
  obtain ⟨A, _, β, hA, hβ⟩ :=
    @exists_etale_int_surjective_of_finite_field (Q.toScheme.residueField w₀)
      (Scheme.instFieldCarrierResidueField _ _) this
  let ρ : Sp A ⟶ Sp ℤ := spMap (Int.castRingHom A)
  have : Etale ρ := HasRingHomProperty.Spec_iff.mpr hA
  let g₁ := pullback.fst π ρ
  let h₁ := pullback.fst u₀ g₁
  let f₁ := pullback.snd u₀ g₁
  let β' : Spec (Q.toScheme.residueField w₀) ⟶ Sp A := spMap β
  let ξ₀ : Spec (Q.toScheme.residueField w₀) ⟶ pullback π ρ :=
    pullback.lift (Q.toScheme.fromSpecResidueField w₀ ≫ u₀) β' (specZIsTerminal.hom_ext _ _)
  let ξ : Spec (Q.toScheme.residueField w₀) ⟶ pullback u₀ g₁ :=
    pullback.lift (Q.toScheme.fromSpecResidueField w₀) ξ₀ (pullback.lift_fst _ _ _).symm
  have hξ : ξ ≫ h₁ = Q.toScheme.fromSpecResidueField w₀ := pullback.lift_fst _ _ _
  have hξ' : ξ ≫ f₁ ≫ pullback.snd π ρ = β' := by
    rw [pullback.lift_snd_assoc, pullback.lift_snd]
  let w₁ := ξ (IsLocalRing.closedPoint (Q.toScheme.residueField w₀))
  have hw₁ : h₁ w₁ = w₀ := by
    rw [← Scheme.Hom.comp_apply, hξ, Scheme.fromSpecResidueField_apply]
  have hgeo₁ : ∀ (K : Type) [Field K] (a b : Spec (.of K) ⟶ pullback u₀ g₁), a ≫ f₁ = b ≫ f₁ →
      a (IsLocalRing.closedPoint K) = w₁ → b (IsLocalRing.closedPoint K) = w₁ → a = b := by
    intro K _ a b e ha hb
    obtain ⟨σ, rfl⟩ := exists_factor_of_lift_fromSpecResidueField h₁ w₀ ξ hξ a ha
    obtain ⟨τ, rfl⟩ := exists_factor_of_lift_fromSpecResidueField h₁ w₀ ξ hξ b hb
    have e' := congr($e ≫ pullback.snd π ρ)
    simp only [Category.assoc, hξ'] at e'
    have e'' : CommRingCat.ofHom β ≫ σ = CommRingCat.ofHom β ≫ τ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp]
      exact e'
    have : σ = τ := by
      ext z
      obtain ⟨z, rfl⟩ := hβ z
      exact congr($e'' z)
    rw [this]

  obtain ⟨O, hO, hOw⟩ : ∃ O : Set ↥(pullback u₀ g₁), IsOpen O ∧ O ∩ f₁ ⁻¹' {f₁ w₁} = {w₁} :=
    isDiscrete_iff_forall_exists_isOpen.mp (f₁.isDiscrete_preimage_singleton (f₁ w₁)) w₁ rfl
  let O' : (pullback u₀ g₁).Opens := ⟨O, hO⟩
  let w₂ : O' := ⟨w₁, (hOw.ge rfl).1⟩
  let f₂ := O'.ι ≫ f₁
  obtain ⟨T, g, _, -, V, -, v, -, _, hv⟩ :=
    exists_etale_isCompl_of_quasiFiniteAt f₂ (x := w₂) rfl (f₂.quasiFiniteAt w₂)
  let k : V.toScheme ⟶ pullback u₀ g₁ := V.ι ≫ pullback.fst f₂ g ≫ O'.ι
  let f : V.toScheme ⟶ T := V.ι ≫ pullback.snd f₂ g
  have hk : k ≫ f₁ = f ≫ g := by
    simp only [k, f, Category.assoc]
    rw [← pullback.condition]
  have hkv : k v = w₁ := by
    simp only [k, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply, hv]
    rfl
  have hfib : ∀ z : V.toScheme, f z = f v → k z = w₁ := fun z hz => by
    refine hOw.le ⟨(pullback.fst f₂ g (V.ι z)).2, ?_⟩
    change f₁ (k z) = f₁ w₁
    rw [← hkv, ← Scheme.Hom.comp_apply k f₁, ← Scheme.Hom.comp_apply k f₁, hk,
      Scheme.Hom.comp_apply f g, Scheme.Hom.comp_apply f g, hz]
  refine exists_opens_etale_of_finite_etale_localisation X π hN W u w U hw hU huniq
    (g ≫ g₁) (k ≫ h₁ ≫ Q.ι) f ?_ (fun Z a b e₁ e₂ => ?_) v ?_ fun K _ a b e hc => ?_
  · rw [← reassoc_of% hk, ← pullback.condition (f := u₀) (g := g₁)]
    simp only [Category.assoc]
    rfl
  · have e₃ : a ≫ k = b ≫ k := by
      apply pullback.hom_ext
      · rw [← cancel_mono Q.ι]
        simpa only [Category.assoc] using e₁
      · rw [Category.assoc a k, Category.assoc b k, hk, reassoc_of% e₂]
    rw [← cancel_mono V.ι]
    apply pullback.hom_ext
    · rw [← cancel_mono O'.ι]
      simpa only [Category.assoc] using e₃
    · simpa only [Category.assoc] using e₂
  · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hkv, hw₁]
    rfl
  · have ha : (a ≫ k) (IsLocalRing.closedPoint K) = w₁ := hfib _ hc
    have hb : (b ≫ k) (IsLocalRing.closedPoint K) = w₁ := hfib _ (e ▸ hc :
      (b ≫ f) (IsLocalRing.closedPoint K) = f v)
    have := hgeo₁ K _ _ (by
      rw [Category.assoc a k, Category.assoc b k, hk, reassoc_of% e]) ha hb
    refine ⟨by rw [reassoc_of% this], ?_⟩
    rw [← Category.assoc, Scheme.Hom.comp_apply, ha, Scheme.Hom.comp_apply, hw₁]
    rfl
end GlobalTheory
