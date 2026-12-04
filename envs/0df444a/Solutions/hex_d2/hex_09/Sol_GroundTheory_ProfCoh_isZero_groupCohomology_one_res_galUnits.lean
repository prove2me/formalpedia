-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_one_res_galUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:16:47.100687+00:00
-- url     : https://prove2.me/submissions/6ffe7e60-62b9-409e-943e-08ff507fd6ea

import Mathlib
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso
import Theorems.hex_4d.hex_58.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_galUnits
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (H : Subgroup Gal(L/K)) :
    IsZero (groupCohomology (Rep.res H.subtype (galUnits.{u} K L)) 1) :=
  (isZero_groupCohomology_one_galUnits (fixedField H) L).of_iso
    (groupCohomologyResGalUnitsIso H 1)
end GroundTheory.ProfCoh
