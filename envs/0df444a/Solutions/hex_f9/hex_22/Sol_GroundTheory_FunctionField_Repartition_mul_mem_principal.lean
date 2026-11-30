-- Prove2me | solution 1 for GroundTheory.FunctionField.Repartition.mul_mem_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:37:52.100129+00:00
-- url     : https://prove2.me/submissions/de5f2014-05bc-49e4-921f-fe6de7a4c685

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Theorems.hex_ba.hex_b6.Thm_GroundTheory_FunctionField_Repartition_mul_diag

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
open GroundTheory.FunctionField.Repartition
namespace GroundTheory.FunctionField.Repartition
theorem _root_.solution (x : K) {a : Repartition k K} (ha : a ∈ principal k K) :
    mul x a ∈ principal k K := by
  obtain ⟨y, rfl⟩ := ha
  rw [mul_diag]
  exact diag_mem_principal _
end GroundTheory.FunctionField.Repartition
