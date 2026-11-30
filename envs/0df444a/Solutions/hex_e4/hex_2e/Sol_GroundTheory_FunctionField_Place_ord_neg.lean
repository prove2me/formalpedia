-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.ord_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:46:49.283791+00:00
-- url     : https://prove2.me/submissions/aaa022ef-9264-45a0-8b6b-4e9efa572178

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open GroundTheory.FunctionField.Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (v : Place k K) (x : K) : v.ord (-x) = v.ord x := by
  simp only [ord, Valuation.map_neg]
end GroundTheory.FunctionField.Place
