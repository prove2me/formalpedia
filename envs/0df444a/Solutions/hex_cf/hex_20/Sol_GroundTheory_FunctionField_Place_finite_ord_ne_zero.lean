-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.finite_ord_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:37:27.451789+00:00
-- url     : https://prove2.me/submissions/67e2403b-916d-4c3b-b1a9-f76b7b28d81a

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Theorems.hex_6a.hex_24.Thm_GroundTheory_FunctionField_Place_finite_ord_pos
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_eb.hex_0b.Thm_GroundTheory_FunctionField_Place_ord_inv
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
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField.Place
theorem _root_.solution (x : K) : {v : Place k K | v.ord x ≠ 0}.Finite := by
  refine ((finite_ord_pos x).union (finite_ord_pos x⁻¹)).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_union, ord_inv] at hv ⊢
  omega
end GroundTheory.FunctionField.Place
