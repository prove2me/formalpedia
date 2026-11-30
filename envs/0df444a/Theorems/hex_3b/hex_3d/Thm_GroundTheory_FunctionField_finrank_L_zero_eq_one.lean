-- Prove2me | Theorems.hex_3b.hex_3d.Thm_GroundTheory_FunctionField_finrank_L_zero_eq_one
-- name    : GroundTheory.FunctionField.finrank_L_zero_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:38.256631+00:00
-- url     : https://prove2.me/theorems/3b3d2f0f-4656-5695-91c9-89d9bed8fea1
-- title:
--   Function Field: finrank L zero eq one
-- statement:
--   The Function Field construction uses the finrank L zero eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean#L142-L144

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open Divisor

theorem GroundTheory.FunctionField.finrank_L_zero_eq_one (hk : algebraicClosure k K = ⊥) :
    finrank k (L (0 : Divisor k K)) = 1 := by sorry
