-- Prove2me | solution 1 for GroundTheory.ProfCoh.QZ.addOrderOf_mk_one_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:49:21.179607+00:00
-- url     : https://prove2.me/submissions/cf27e450-60c2-4c2b-b76f-a03e30b34b63

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
open GroundTheory.ProfCoh.QZ
namespace GroundTheory.ProfCoh.QZ
theorem _root_.solution {n : ℕ} (hn : 0 < n) : addOrderOf (mk (1 / n)) = n := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  exact AddCircle.addOrderOf_period_div (p := (1 : ℚ)) hn
end GroundTheory.ProfCoh.QZ
