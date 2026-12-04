-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_cohomology_of_forall_isZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:46:26.516819+00:00
-- url     : https://prove2.me/submissions/14ed6456-288d-4dab-b3d9-1ccc0e665542

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Theorems.hex_ff.hex_a9.Thm_GroundTheory_ProfCoh_exists_inflation_eq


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
open CategoryTheory CategoryTheory.Limits groupCohomology IntermediateField
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k G) [IsDiscreteRep A] (n : ℕ)
    (h : ∀ U : OpenNormalSubgroup G,
      IsZero (groupCohomology (A.quotientToInvariants (U : Subgroup G)) n)) :
    IsZero (cohomology A n) := by
  have hz : ∀ z : cohomology A n, z = 0 := fun z => by
    obtain ⟨U, w, rfl⟩ := exists_inflation_eq A n z
    have := ModuleCat.subsingleton_of_isZero (h U)
    rw [Subsingleton.elim w 0, map_zero]
  have : Subsingleton (cohomology A n) := ⟨fun x y => by rw [hz x, hz y]⟩
  exact ModuleCat.isZero_of_subsingleton _
end GroundTheory.ProfCoh
