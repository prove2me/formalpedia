-- Prove2me | Theorems.hex_13.hex_fb.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_ideleClassRep_dvd_of_tower
-- name    : GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_dvd_of_tower
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:03.559531+00:00
-- url     : https://prove2.me/theorems/13fb51b6-8d3e-527a-9751-c4cccfbfe392
-- title:
--   Prof Coh: nat Card group Cohomology two idele Class Rep dvd of tower
-- statement:
--   The Prof Coh construction uses the nat Card group Cohomology two idele Class Rep dvd of tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelTower.lean#L119-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelTower.lean#L119-L147

import Mathlib
import Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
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
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module IntermediateField
variable (K F M : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Field M]
  [NumberField M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
variable [Normal K F] [IsGalois K M]
variable {K F M}

theorem GroundTheory.ProfCoh.natCard_groupCohomology_two_ideleClassRep_dvd_of_tower
    (hM1 : IsZero (groupCohomology (ideleClassRep F M) 1))
    (hM2 : Nat.card (groupCohomology (ideleClassRep F M) 2) ∣ finrank F M)
    (hF2 : Nat.card (groupCohomology (ideleClassRep K F) 2) ∣ finrank K F) :
    Nat.card (groupCohomology (ideleClassRep K M) 2) ∣ finrank K M := by sorry
