-- Prove2me | Theorems.hex_40.hex_4f.Thm_GroundTheory_ProfCoh_finite_groupCohomology_two_galUnits
-- name    : GroundTheory.ProfCoh.finite_groupCohomology_two_galUnits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:56.231199+00:00
-- url     : https://prove2.me/theorems/404f7f14-266b-5874-a6f9-5cd2b1281783
-- title:
--   Prof Coh: finite group Cohomology two gal Units
-- statement:
--   The Prof Coh construction uses the finite group Cohomology two gal Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderBound.lean#L141-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderBound.lean#L141-L144

import Mathlib
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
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
variable {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.finite_groupCohomology_two_galUnits :
    Finite (groupCohomology (galUnits.{u} K L) 2) := by sorry
