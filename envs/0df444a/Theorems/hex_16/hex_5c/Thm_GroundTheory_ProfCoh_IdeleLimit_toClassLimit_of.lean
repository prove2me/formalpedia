-- Prove2me | Theorems.hex_16.hex_5c.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_of
-- name    : GroundTheory.ProfCoh.IdeleLimit.toClassLimit_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:28:48.890147+00:00
-- url     : https://prove2.me/theorems/165cbe19-b876-5718-9d06-cd34b091606f
-- title:
--   Idele Limit: to Class Limit of
-- statement:
--   The Idele Limit construction uses the to Class Limit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/SmulOfEqOfMemFixingSubgroup.lean#L211-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/SmulOfEqOfMemFixingSubgroup.lean#L211-L213

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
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

theorem GroundTheory.ProfCoh.IdeleLimit.toClassLimit_of (F : FiniteSubfield) (x : IdeleGroup F.1) :
    toClassLimit (of F x) = IdeleClassLimit.of F (IdeleClassGroup.mk F.1 x) := by sorry

attribute [defeq] GroundTheory.ProfCoh.IdeleLimit.toClassLimit_of
