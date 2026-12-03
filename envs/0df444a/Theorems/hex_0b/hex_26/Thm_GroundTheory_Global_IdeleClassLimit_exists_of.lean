-- Prove2me | Theorems.hex_0b.hex_26.Thm_GroundTheory_Global_IdeleClassLimit_exists_of
-- name    : GroundTheory.Global.IdeleClassLimit.exists_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:33:35.353525+00:00
-- url     : https://prove2.me/theorems/0b26f492-fc2a-593a-bd39-6aeee0126b04
-- title:
--   Idele Class Limit: exists of
-- statement:
--   The Idele Class Limit construction uses the exists of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/IdeleClassMapIdeleClassMap.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/IdeleClassMapIdeleClassMap.lean#L98-L102

import Mathlib
import Definitions.hex_41.hex_cb.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Character
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_a9.hex_3c.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassMapIdeleClassMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit

theorem GroundTheory.Global.IdeleClassLimit.exists_of (z : IdeleClassLimit) : ∃ (F : FiniteSubfield) (c : IdeleClassGroup F.1),
    of F c = z := by sorry
