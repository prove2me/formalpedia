-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_isGenericPoint_image_of_isClosedEmbedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:23:24.26591+00:00
-- url     : https://prove2.me/submissions/21614e69-0fde-4711-b1d1-d0f2e888c274

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_6b.hex_2b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_AffineResolutionRule
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_58.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FunctorialPrincipalization
import Definitions.hex_81.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineResolutionConditions
import Definitions.hex_5f.hex_cf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedComponents
import Definitions.hex_a9.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_GenericPointsAvoidCenter
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_34.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SmoothLocusPreimageDense
import Theorems.hex_b3.hex_3f.Thm_FunctorialResolution_EmbeddedResolution_isGenericPoint_image_of_isClosed
import Theorems.hex_38.hex_15.Thm_FunctorialResolution_EmbeddedResolution_isIrreducible_preimage_of_isClosedEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {f : X → W} (hf : Topology.IsClosedEmbedding f) {F : Set (Set W)}
    (hF : ∀ Z ∈ F, Z ∈ irreducibleComponents W) (hun : ⋃₀ F = Set.range f)
    {C : Set X} (hC : C ∈ irreducibleComponents X) {η : X} (hη : IsGenericPoint η C) :
    ∃ Z ∈ F, IsGenericPoint (f η) Z := by
  have hη' : closure ({η} : Set X) = C := hη
  have hmem : f η ∈ ⋃₀ F := by
    rw [hun]
    exact ⟨η, rfl⟩
  obtain ⟨Z, hZF, hZ⟩ := hmem
  refine ⟨Z, hZF, ?_⟩
  have hZcomp : Z ∈ irreducibleComponents W := hF Z hZF
  have hZcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZcomp
  have hZran : Z ⊆ Set.range f := by
    intro w hw
    rw [← hun]
    exact ⟨Z, hZF, hw⟩
  have hpre : IsIrreducible (f ⁻¹' Z) :=
    isIrreducible_preimage_of_isClosedEmbedding hf hZran hZcomp.1
  have hsub : C ⊆ f ⁻¹' Z := by
    rw [← hη']
    exact (hZcl.preimage hf.continuous).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hZ)
  have heq : f ⁻¹' Z = C := Set.Subset.antisymm (hC.2 hpre hsub) hsub
  have himg : f '' C = Z := by
    rw [← heq, Set.image_preimage_eq_of_subset hZran]
  have hgen : IsGenericPoint (f η) (f '' C) :=
    isGenericPoint_image_of_isClosed hf.continuous hη (by rw [himg]; exact hZcl)
  rwa [himg] at hgen
end FunctorialResolution.EmbeddedResolution
