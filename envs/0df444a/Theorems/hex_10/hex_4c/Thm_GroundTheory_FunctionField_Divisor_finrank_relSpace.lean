-- Prove2me | Theorems.hex_10.hex_4c.Thm_GroundTheory_FunctionField_Divisor_finrank_relSpace
-- name    : GroundTheory.FunctionField.Divisor.finrank_relSpace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:07:36.164752+00:00
-- url     : https://prove2.me/theorems/104cd34a-931c-5ba0-b8c7-a7d8f4c8a7ba
-- title:
--   Divisor: finrank rel Space
-- statement:
--   The Divisor construction uses the finrank rel Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Repartition.lean#L488-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Repartition.lean#L488-L492

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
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
open Module
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor
open Repartition

theorem GroundTheory.FunctionField.Divisor.finrank_relSpace {D E : Divisor k K} (h : D ≤ E) :
    (finrank k (relSpace D E) : ℤ) =
      (deg E - deg D) - ((finrank k (L E) : ℤ) - finrank k (L D)) := by sorry
