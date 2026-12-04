-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_eq_smul_of_smulSubrep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:31:41.166988+00:00
-- url     : https://prove2.me/submissions/b60316ea-e0b2-4a0c-83e9-38d999e10bdd

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (c : k)
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : smulSubrep M c) : ∃ m : M, x.1 = c • m := by
  obtain ⟨y, m, rfl⟩ := x
  exact ⟨m, rfl⟩
end GroundTheory.ProfCoh
