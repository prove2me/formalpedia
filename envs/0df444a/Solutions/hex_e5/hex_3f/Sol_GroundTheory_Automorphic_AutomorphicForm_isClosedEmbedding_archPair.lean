-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.isClosedEmbedding_archPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:14.319209+00:00
-- url     : https://prove2.me/submissions/60331670-0b62-42f5-a2a5-1ad0ddb71a0b

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution :
    Topology.IsClosedEmbedding (fun a : archGroup K n =>
      Units.embedProduct (ArchMatrix K n) (a : (ArchMatrix K n)ˣ)) := by
  have hcl : IsClosed ((archGroup K n : Subgroup (ArchMatrix K n)ˣ) : Set (ArchMatrix K n)ˣ) := by
    rw [show ((archGroup K n : Subgroup (ArchMatrix K n)ˣ) : Set (ArchMatrix K n)ˣ) = Set.univ from
      Subgroup.coe_top]
    exact isClosed_univ
  exact Units.isClosedEmbedding_embedProduct.comp hcl.isClosedEmbedding_subtypeVal
end GroundTheory.Automorphic.AutomorphicForm
