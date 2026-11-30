-- Prove2me | solution 1 for GroundTheory.GroupCoh.isZero_groupCohomology_res_splittingModule_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:25.31751+00:00
-- url     : https://prove2.me/submissions/7500e548-8d7f-48b1-bdd0-dead6be79408

import Mathlib
import Definitions.hex_17.hex_fe.Def_GroundTheory_TateCohomology_SplittingModule
import Definitions.hex_3f.hex_eb.Def_GroundTheory_TateCohomology_CohTrivial
import Definitions.hex_da.hex_64.Def_GroundTheory_TateCohomology_ResCores
import Definitions.hex_d2.hex_36.Def_GroundTheory_TateCohomology_SplittingCohTrivial
import Theorems.hex_6f.hex_a7.Thm_P2M_GroundTheory_GroupCoh_isZero_X__succ_of_surjective___b08f0fe960cc
import Theorems.hex_8d.hex_e1.Thm_P2M_GroundTheory_GroupCoh_split__surjective_ddf379839ca5
import Theorems.hex_c8.hex_0e.Thm_GroundTheory_GroupCoh_isZero_groupCohomology_res_augIdeal_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory Limits groupCohomology Rep
open GroundTheory GroundTheory.GroupCoh
universe u
variable {G : Type} [Group G] [Fintype G] (M : Rep ℤ G) (u : groupCohomology M 2)
variable (S : Subgroup G) [Fintype S]
namespace GroundTheory.GroupCoh
theorem _root_.solution
    (h3 : ∀ y : groupCohomology (res S.subtype M) 2, ∃ m : ℤ, y = m • resClass M u S) :
    IsZero (groupCohomology (res S.subtype (splittingModule M u)) 2) :=
  isZero_X₂_succ_of_surjective_δ ((shortExact_res S.subtype).2 (splittingSES_shortExact M u)) 1
    (isZero_groupCohomology_res_augIdeal_two S) (splitδ_surjective M u S h3)
end GroundTheory.GroupCoh
