-- Prove2me | Theorems.hex_1c.hex_be.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_galUnits_of_isCyclic
-- name    : GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_of_isCyclic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:41:36.262277+00:00
-- url     : https://prove2.me/theorems/1cbee9f9-118a-5e9f-9cc8-3adbfbf26625
-- title:
--   Prof Coh: nat Card group Cohomology two gal Units of is Cyclic
-- statement:
--   The Prof Coh construction uses the nat Card group Cohomology two gal Units of is Cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderCyclic.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderCyclic.lean#L68-L79

import Mathlib
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_a4.hex_eb.Def_GroundTheory_LocalFields_HerbrandLocal
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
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
open CategoryTheory
universe u
variable {K L : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_of_isCyclic [IsCyclic Gal(L/K)] :
    Nat.card (groupCohomology (galUnits.{u} K L) 2) = Module.finrank K L := by sorry
