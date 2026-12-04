-- Prove2me | Theorems.hex_17.hex_89.Thm_GroundTheory_ProfCoh_ClassFormation_subsingleton_cohomology_top_of_three_le_int
-- name    : GroundTheory.ProfCoh.ClassFormation.subsingleton_cohomology_top_of_three_le_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:42:36.991056+00:00
-- url     : https://prove2.me/theorems/17892ab8-129b-5d0d-a4a4-4d25c5487f55
-- title:
--   Class Formation: subsingleton cohomology top of three le int
-- statement:
--   The Class Formation construction uses the subsingleton cohomology top of three le int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/SubsingletonCohomologyTopOfThreeLeInt.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/SubsingletonCohomologyTopOfThreeLeInt.lean#L124-L126

import Mathlib
import Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_c9.hex_9f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_SubsingletonCohomologyTopOfThreeLeInt
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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
open CategoryTheory Limits MonoidalCategory groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} ℤ G} [IsDiscreteRep C] (F : ClassFormation C)
include F

theorem GroundTheory.ProfCoh.ClassFormation.subsingleton_cohomology_top_of_three_le_int {r : ℕ} (hr : 3 ≤ r) :
    Subsingleton (cohomology C r) := by sorry
