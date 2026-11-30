-- Prove2me | solution 1 for PositivityTheory.Xgn.CurveExistence.val_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:31:36.725451+00:00
-- url     : https://prove2.me/submissions/fb01b718-e68b-4752-9a0f-5fa4c7234a68

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_b4.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueValuationRingLift
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCurveThroughSpecialPoint
import Theorems.hex_42.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_unitAt_iff
import Theorems.hex_2d.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_genMap_specializes
import Theorems.hex_ac.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_stalk_square


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CurveExistence
open IsLocalRing
namespace PositivityTheory.Xgn.CurveExistence
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hξ : IsCptGen ξ)
    (x : Cpt ξ) {R : Type} [CommRing R] [IsLocalRing R] (φ : X.presheaf.stalk x.1 →+* R)
    (h : genPt ξ ⤳ centre (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x.1)) (σ : X.presheaf.stalk x.1) :
    ValAt ξ (Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x.1) (genMap ξ x σ) (φ σ) ∧
      (IsUnit (φ σ) → unitAt ξ ⟨_, h⟩ (genMap ξ x σ)) := by
  set η : Spec (CommRingCat.of R) ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x.1 with hη
  have hs : centre η ⤳ x.1 := by
    have : centre η ∈ Set.range (X.fromSpecStalk x.1) := ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  have key := ProjectiveLinePlaces.stalk_square hs (𝟙 _) (Scheme.stalkClosedPointTo η) (CommRingCat.ofHom φ)
    ((Scheme.Spec_stalkClosedPointTo_fromSpecStalk η).trans (by rw [Spec.map_id, Category.id_comp]; exact hη))
  have k2 : (Scheme.stalkClosedPointTo η).hom ((X.presheaf.stalkSpecializes hs).hom σ) = φ σ :=
    congrArg (fun g => g.hom σ) key
  have k3 := ProjectiveLinePlaces.genMap_specializes (ξ := ξ) hs h x.2 σ
  refine ⟨⟨h, _, k3, k2⟩, fun hu => (CptModel.unitAt_iff ξ _ _).2 ⟨_, ?_, k3⟩⟩
  have hl := Scheme.isLocalHom_stalkClosedPointTo η
  exact hl.map_nonunit _ (by rw [← k2] at hu; exact hu)
end PositivityTheory.Xgn.CurveExistence
