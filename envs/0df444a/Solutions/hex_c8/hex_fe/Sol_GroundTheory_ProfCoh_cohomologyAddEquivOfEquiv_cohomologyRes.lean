-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyAddEquivOfEquiv_cohomologyRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:59.558814+00:00
-- url     : https://prove2.me/submissions/5b70003b-2b9a-4081-b9a1-759a7ce48d81

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
import Theorems.hex_d7.hex_47.Thm_GroundTheory_ProfCoh_cohomologyAddEquivOfEquiv_mapAlong
import Theorems.hex_48.hex_2a.Thm_GroundTheory_ProfCoh_cohomologyRes_eq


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
variable {k k' G : Type u} [CommRing k] [CommRing k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {A : Rep.{u} k G} {A' : Rep.{u} k' G} [IsDiscreteRep A]
  [IsDiscreteRep A'] (e : A ≃+ A') (he : ∀ (g : G) (a : A), e (A.ρ g a) = A'.ρ g (e a))
namespace GroundTheory.ProfCoh
theorem _root_.solution (S : Subgroup G) (n : ℕ) (x : cohomology A n) :
    cohomologyAddEquivOfEquiv (A := Rep.res S.subtype A) (A' := Rep.res S.subtype A') e
        (fun s a => he s a) n ((cohomologyRes A S n).hom x) =
      (cohomologyRes A' S n).hom (cohomologyAddEquivOfEquiv e he n x) := by
  rw [cohomologyRes_eq, cohomologyRes_eq]
  exact cohomologyAddEquivOfEquiv_mapAlong e he S.subtype (continuous_subgroup_subtype S)
    (B := Rep.res S.subtype A) (B' := Rep.res S.subtype A') e (fun s a => he s a) (𝟙 _) (𝟙 _)
    (fun _ => rfl) n x
end GroundTheory.ProfCoh
