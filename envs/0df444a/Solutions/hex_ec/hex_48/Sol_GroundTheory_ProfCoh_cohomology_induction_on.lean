-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomology_induction_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:29.132165+00:00
-- url     : https://prove2.me/submissions/0b43faa3-7ae9-4924-aea8-f3f554a62728

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles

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
open CategoryTheory MonoidalCategory groupCohomology
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable {A : Rep.{u} k G} [IsDiscreteRep A] {p : ℕ}
omit [IsTopologicalGroup H]
namespace GroundTheory.ProfCoh
theorem _root_.solution {C : cohomology A p → Prop} (z : cohomology A p)
    (h : ∀ x : cocycles A p, C (cohomologyπ A p x)) : C z := by
  obtain ⟨x, rfl⟩ := cohomologyπ_surjective A p z
  exact h x
end GroundTheory.ProfCoh
