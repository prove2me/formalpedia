-- Prove2me | Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
-- name    : GroundTheory.Global.IdeleClassLimit.of_ideleClassMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:34:28.422956+00:00
-- url     : https://prove2.me/theorems/13e36b1c-c9d3-5334-90be-54db783f5bac
-- title:
--   Idele Class Limit: of idele Class Map
-- statement:
--   The Idele Class Limit construction uses the of idele Class Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/IdeleClassMapIdeleClassMap.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/IdeleClassMapIdeleClassMap.lean#L87-L92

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

theorem GroundTheory.Global.IdeleClassLimit.of_ideleClassMap {F E : FiniteSubfield} (h : F ≤ E) (c : IdeleClassGroup F.1) :
    of E (FiniteSubfield.ideleClassMap h c) = of F c := by sorry
