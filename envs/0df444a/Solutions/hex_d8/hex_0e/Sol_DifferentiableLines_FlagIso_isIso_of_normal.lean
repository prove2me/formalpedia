-- Prove2me | solution 1 for DifferentiableLines.FlagIso.isIso_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:05:20.439614+00:00
-- url     : https://prove2.me/submissions/89f19bd5-fbd2-41f1-8574-8caf2de2a315

import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_bb.hex_83.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_IsIsoOfIntegral
import Theorems.hex_11.hex_c8.Thm_DifferentiableLines_FlagIso_isIso_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open DifferentiableLines DifferentiableLines.FlagIso
namespace DifferentiableLines.FlagIso
theorem _root_.solution {X Z : Scheme.{0}} (f : X ⟶ Z) [IsProper f] [LocallyQuasiFinite f] [IsReduced X]
    [IsLocallyNoetherian Z] (hZ : IsNormalScheme Z) (O : Z.Opens) (hO : Dense (O : Set Z))
    (dO : Dense ((f ⁻¹ᵁ O : X.Opens) : Set X))
    (mono : ∀ (W : Scheme.{0}) (a a' : W ⟶ X), (∀ w, f (a w) ∈ O) → a ≫ f = a' ≫ f → a = a')
    (surj : ∀ z ∈ O, ∃ x, f x = z) : IsIso f := by
  have := GlobalTheory.IsNormalScheme.of_pred hZ
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := MorphismProperty.isomorphisms Scheme) fun z => ?_
  let V : Z.Opens := GlobalTheory.IsNormalScheme.component ⟨_, irreducibleComponent_mem_irreducibleComponents z⟩
  have hz : z ∈ V := mem_irreducibleComponent
  refine ⟨V, hz, ?_⟩
  have : IsIntegral V.toScheme := GlobalTheory.IsNormalScheme.isIntegral_component _
  have : IsProper (f ∣_ V) := IsZariskiLocalAtTarget.restrict (P := @IsProper) ‹_› V
  have : LocallyQuasiFinite (f ∣_ V) :=
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) (isPullback_morphismRestrict f V).flip ‹_›
  refine isIso_of_integral (f ∣_ V) (V.ι ⁻¹ᵁ O) ?_ ?_ (fun W a a' ha e => ?_) fun y hy => ?_
  · obtain ⟨y, hy, hy'⟩ := hO.inter_open_nonempty V V.isOpen ⟨z, hz⟩
    exact ⟨⟨y, hy⟩, hy'⟩
  · rw [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage]
    exact dO.preimage (f ⁻¹ᵁ V).ι.isOpenEmbedding.isOpenMap
  · rw [← cancel_mono (f ⁻¹ᵁ V).ι]
    refine mono W _ _ (fun w => ?_) ?_
    · have := ha w
      change ((f ∣_ V) (a w)).1 ∈ O at this
      rwa [morphismRestrict_base_coe] at this
    · rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, e, Category.assoc]
  · obtain ⟨x, hx⟩ := surj y.1 hy
    exact ⟨⟨x, show f x ∈ V from hx ▸ y.2⟩, Subtype.ext ((morphismRestrict_base_coe _ _ _).trans hx)⟩
end DifferentiableLines.FlagIso
