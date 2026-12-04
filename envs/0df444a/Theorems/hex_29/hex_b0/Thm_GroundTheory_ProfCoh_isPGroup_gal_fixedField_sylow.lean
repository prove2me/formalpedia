-- Prove2me | Theorems.hex_29.hex_b0.Thm_GroundTheory_ProfCoh_isPGroup_gal_fixedField_sylow
-- name    : GroundTheory.ProfCoh.isPGroup_gal_fixedField_sylow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:19:31.522656+00:00
-- url     : https://prove2.me/theorems/29b0a624-1672-5872-90fc-e34d7642984b
-- title:
--   Prof Coh: is PGroup gal fixed Field sylow
-- statement:
--   The Prof Coh construction uses the is PGroup gal fixed Field sylow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/NatCardGroupCohomologyTwoIdeleClassRepDvd.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/NatCardGroupCohomologyTwoIdeleClassRepDvd.lean#L76-L78

import Mathlib
import Definitions.hex_59.hex_72.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelTower
import Definitions.hex_68.hex_0f.Def_GroundTheory_TateCohomology_TateResEqZeroOfNsmulEqZero
import Definitions.hex_57.hex_4e.Def_GroundTheory_TateCohomology_ResCoresPos
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_37.hex_03.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_NatCardGroupCohomologyTwoIdeleClassRepDvd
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
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
omit [IsGalois K L]

theorem GroundTheory.ProfCoh.isPGroup_gal_fixedField_sylow {p : ℕ} (P : Sylow p Gal(L/K)) :
    IsPGroup p Gal(L/fixedField (P : Subgroup Gal(L/K))) := by sorry
