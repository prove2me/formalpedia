-- Prove2me | Theorems.hex_33.hex_53.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_galUnits_dvd_of_finrank
-- name    : GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_dvd_of_finrank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:38.714793+00:00
-- url     : https://prove2.me/theorems/33532325-f8b1-5d3f-a60c-bb8a5bd3955b
-- title:
--   Prof Coh: nat Card group Cohomology two gal Units dvd of finrank
-- statement:
--   The Prof Coh construction uses the nat Card group Cohomology two gal Units dvd of finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderBound.lean#L99-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/OrderBound.lean#L99-L126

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

theorem GroundTheory.ProfCoh.natCard_groupCohomology_two_galUnits_dvd_of_finrank (n : ℕ) :
    ∀ (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K]
      [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
      [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L],
      Module.finrank K L = n → Nat.card (groupCohomology (galUnits.{u} K L) 2) ∣ n := by sorry
