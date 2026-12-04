-- Prove2me | Theorems.hex_3f.hex_3d.Thm_GroundTheory_ProfCoh_IdeleLimit_of_injective
-- name    : GroundTheory.ProfCoh.IdeleLimit.of_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:25.305081+00:00
-- url     : https://prove2.me/theorems/3f3de76c-e1a2-5a4a-9a57-9657a61660ee
-- title:
--   Idele Limit: of injective
-- statement:
--   The Idele Limit construction uses the of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/SmulOfEqOfMemFixingSubgroup.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/SmulOfEqOfMemFixingSubgroup.lean#L77-L78

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
import Theorems.hex_e7.hex_fe.Thm_GroundTheory_Global_IdeleClassLimit_of_injective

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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
open FiniteSubfield

theorem GroundTheory.ProfCoh.IdeleLimit.of_injective (F : FiniteSubfield) : Function.Injective (of F) := by sorry
