-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.extensionEmbeddingOfIsReal_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:09.903275+00:00
-- url     : https://prove2.me/submissions/fbdc624a-c87a-4198-9b2d-30bd9515476c

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (z : mixedSpace K) {w : InfinitePlace K} (hw : IsReal w) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z w) = z.1 ⟨w, hw⟩ := by
  have := InfiniteAdeleRing.ringEquiv_mixedSpace_apply K
    ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z)
  rw [RingEquiv.apply_symm_apply] at this
  exact (congrArg (fun p : mixedSpace K => p.1 ⟨w, hw⟩) this).symm
end GroundTheory.Automorphic.AutomorphicForm
