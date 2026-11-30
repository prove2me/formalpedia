-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyInflQuot_cohomologyRes_fundamentalClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:13:36.387213+00:00
-- url     : https://prove2.me/submissions/5c210451-7377-42ee-9858-6cc2db5ba79f

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
import Theorems.hex_77.hex_f8.Thm_GroundTheory_ProfCoh_QZ_nsmul_mk_one_div_mul
import Theorems.hex_22.hex_55.Thm_GroundTheory_ProfCoh_relIndex_ne_zero_of_isOpen
import Theorems.hex_71.hex_bc.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyInfl_fundamentalClass
import Theorems.hex_6f.hex_e8.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyInflQuot_cohomologyRes
import Theorems.hex_bd.hex_33.Thm_GroundTheory_ProfCoh_le_quotPreimage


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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
variable (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U))
include hVU
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution
    (hVinj : Function.Injective (F.inv V))
    (hex : ∃ x : H2Open C U, F.inv U x = QZ.mk (1 / ((V : Subgroup G).relIndex U : ℚ))) :
    F.inv (quotPreimageOpen hVU S) ((cohomologyInflQuot C S 2).hom
        ((cohomologyRes ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants
          ((V : Subgroup G).subgroupOf U)) S 2).hom (F.fundamentalClass U V))) =
      QZ.mk (1 / ((V : Subgroup G).relIndex (quotPreimageOpen hVU S : Subgroup G) : ℚ)) := by
  have hVW : V ≤ quotPreimageOpen hVU S :=
    le_quotPreimage (show (V : Subgroup G) ≤ U from hVU) S
  have hidx : (V : Subgroup G).relIndex U =
      (quotPreimageOpen hVU S : Subgroup G).relIndex U *
        (V : Subgroup G).relIndex (quotPreimageOpen hVU S : Subgroup G) := by
    rw [mul_comm]
    exact (Subgroup.relIndex_mul_relIndex _ _ _ hVW (quotPreimage_le S)).symm
  rw [F.inv_cohomologyInflQuot_cohomologyRes hVU S, F.inv_cohomologyInfl_fundamentalClass hVU
    hVinj hex, hidx, QZ.nsmul_mk_one_div_mul (relIndex_ne_zero_of_isOpen
      (quotPreimageOpen hVU S).isOpen _)]
end GroundTheory.ProfCoh.PreClassFormation
