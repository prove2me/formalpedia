-- Prove2me | solution 1 for P2M_GroundTheory_FunctionField_Place_valuation_aeval_le_one__e9c953212819
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:46:47.810528+00:00
-- url     : https://prove2.me/submissions/6e92c738-5728-4de9-920b-27450a9549f7

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_fa.hex_38.Thm_GroundTheory_FunctionField_Place_valuation_le_one_iff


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
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (v : Place k K) {x : K} (hx : v.valuation x ≤ 1) (p : k[X]) :
    v.valuation (aeval x p) ≤ 1 := by
  rw [v.valuation_le_one_iff] at hx ⊢
  exact (v.ring.valuation_le_one_iff _).1 (v.valuation_aeval_le_one hx p)
end GroundTheory.FunctionField.Place
