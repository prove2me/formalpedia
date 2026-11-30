-- Prove2me | solution 1 for CrystallineSemistableComparison.smooth_snd_of_isStrictlySemistable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:57:35.060264+00:00
-- url     : https://prove2.me/submissions/51c30468-8d48-4ebb-8b4a-452fadce078c

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableModel
import Definitions.hex_f4.hex_36.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SmoothSndOfIsStrictlySemistable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open CrystallineSemistableComparison
set_option maxHeartbeats 1000000
namespace CrystallineSemistableComparison
theorem _root_.solution {O K : Type} [CommRing O] [CommRing K] [Algebra O K] (ϖ : O)
    [IsLocalization.Away ϖ K] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of O))
    (hss : GlobalTheory.Et.IsStrictlySemistable ϖ p)
    (hsm : ∀ m r : ℕ, 1 ≤ r → r ≤ m →
      (IsLocalization.Away.map K (Localization.Away (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r) ϖ))
        (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r)) ϖ).Smooth) :
    Smooth (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap O K)))) := by
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  set j := Spec.map (CommRingCat.ofHom (algebraMap O K))
  have hgen := IsPullback.of_hasPullback p j
  choose W hW hxW m r h1 h2 ψ hψe hψ using hss
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun x : X ↦ (pullback.fst p j) ⁻¹ᵁ W x) ?_ ?_
  · rw [eq_top_iff]
    intro z _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨pullback.fst p j z, hxW _⟩
  intro x
  set B := GlobalTheory.Et.ssModel O ϖ (m x) (r x)
  set s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of O) := Spec.map (CommRingCat.ofHom (algebraMap O B))
  set φ : (W x).toScheme ⟶ Spec (CommRingCat.of B) := (hW x).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (ψ x))
  have hφ : (W x).ι ≫ p = φ ≫ s := by
    have e1 : (W x).ι = (hW x).isoSpec.hom ≫ (hW x).fromSpec := by
      rw [← (hW x).isoSpec_inv_ι, Iso.hom_inv_id_assoc]
    have e2 := IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top (Spec (CommRingCat.of O))) (hW x) le_top
    rw [e1, Category.assoc, ← e2]
    simp only [φ, s, Category.assoc, ← Spec.map_comp]
    congr 2
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact (hψ x).symm
  set Bϖ := Localization.Away (algebraMap O B ϖ)
  set σ : K →+* Bϖ := IsLocalization.Away.map K Bϖ (algebraMap O B) ϖ
  have hH : σ.comp (algebraMap O K) = (algebraMap B Bϖ).comp (algebraMap O B) := by
    simp only [σ, IsLocalization.Away.map]
    exact IsLocalization.map_comp _
  have : IsLocalization ((Submonoid.powers ϖ).map (algebraMap O B)) Bϖ := by
    rw [Submonoid.map_powers]; infer_instance
  have hpush := CommRingCat.isPushout_of_isLocalization (algebraMap O B) σ hH (Submonoid.powers ϖ)
  have hbot := isPullback_SpecMap_of_isPushout _ _ _ _ hpush
  have hout := (isPullback_morphismRestrict (pullback.fst p j) (W x)).paste_vert hgen
  rw [hφ] at hout
  have hw : ((pullback.fst p j ∣_ W x) ≫ φ) ≫ s =
      (((pullback.fst p j) ⁻¹ᵁ W x).ι ≫ pullback.snd p j) ≫ j := by
    rw [Category.assoc]; exact hout.w
  set t := hbot.lift _ _ hw
  have ht1 : t ≫ Spec.map (CommRingCat.ofHom (algebraMap B Bϖ)) = (pullback.fst p j ∣_ W x) ≫ φ :=
    hbot.lift_fst _ _ hw
  have ht2 : t ≫ Spec.map (CommRingCat.ofHom σ) = ((pullback.fst p j) ⁻¹ᵁ W x).ι ≫ pullback.snd p j :=
    hbot.lift_snd _ _ hw
  rw [← ht2] at hout
  have hleft := IsPullback.of_bot hout ht1.symm hbot
  have : Etale (Spec.map (CommRingCat.ofHom (ψ x))) := HasRingHomProperty.Spec_iff.mpr (hψe x)
  have : Etale φ := inferInstance
  have : Etale t := MorphismProperty.of_isPullback hleft ‹Etale φ›
  have : Smooth (Spec.map (CommRingCat.ofHom σ)) := HasRingHomProperty.Spec_iff.mpr (hsm _ _ (h1 x) (h2 x))
  rw [← ht2]
  infer_instance
end CrystallineSemistableComparison
