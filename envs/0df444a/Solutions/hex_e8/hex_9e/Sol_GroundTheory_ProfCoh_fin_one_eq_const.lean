-- Prove2me | solution 1 for GroundTheory.ProfCoh.fin_one_eq_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:31:22.020785+00:00
-- url     : https://prove2.me/submissions/36228ec4-5a99-438c-aa42-4a0394f023ed

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants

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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
omit [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (g : Fin 1 → G) : g = fun _ => g 0 :=
  funext fun i => by rw [Subsingleton.elim i 0]
end GroundTheory.ProfCoh
