-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsInfl_comp_unitsRes_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:43:45.496144+00:00
-- url     : https://prove2.me/submissions/2c4cb984-5fd9-455c-b20a-615782b9009d

import Mathlib
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_e3.hex_a8.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderScalars
import Definitions.hex_c8.hex_00.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_UnramifiedRes
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
import Theorems.hex_a9.hex_b5.Thm_GroundTheory_ProfCoh_h2GalUnitsAddEquiv_unitsRes_unitsInfl
import Theorems.hex_6b.hex_47.Thm_GroundTheory_ProfCoh_mem_range_unramifiedInv_iff
import Theorems.hex_41.hex_68.Thm_GroundTheory_ProfCoh_unramifiedInv_injective
import Theorems.hex_cf.hex_02.Thm_GroundTheory_ProfCoh_unramifiedInv_unitsResH2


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
open CategoryTheory CategoryTheory.Limits groupCohomology GroundTheory.LocalField ValuativeRel
  IntermediateField
variable (K K' L L' : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [IsUnramified K L] [Field K'] [Field L'] [Algebra K K'] [Algebra K L'] [Algebra K' L']
  [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L'] [Normal K L]
variable [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [ValuativeRel L']
  [TopologicalSpace L'] [IsNonarchimedeanLocalField L'] [ValuativeExtension K K']
  [ValuativeExtension K' L'] [ValuativeExtension L L'] [FiniteDimensional K K']
  [FiniteDimensional K' L'] [IsUnramified K' L']
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : Module.finrank K L ∣ Module.finrank K K') :
    unitsInfl K L L' 2 ≫ unitsRes K K' L' 2 = 0 := by
  ext y
  apply (h2GalUnitsAddEquiv K' L').injective
  rw [h2GalUnitsAddEquiv_unitsRes_unitsInfl, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  apply unramifiedInv_injective K' L'
  rw [unramifiedInv_unitsResH2, map_zero]
  obtain ⟨m, hm⟩ := h
  have hz := (mem_range_unramifiedInv_iff K L (unramifiedInv K L (h2GalUnitsAddEquiv K L y))).1
    ⟨_, rfl⟩
  rw [hm, mul_comm, mul_nsmul, smul_comm, hz, nsmul_zero]
end GroundTheory.ProfCoh
