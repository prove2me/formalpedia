-- Prove2me | Theorems.hex_06.hex_27.Thm_mem_connectedComponentIn_of_mem_closure
-- name    : mem_connectedComponentIn_of_mem_closure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:49.384283+00:00
-- url     : https://prove2.me/theorems/06278c46-b0c5-531d-af3a-67ab6c9ec3dd
-- title:
--   mem connected Component In of mem closure: mem connected Component In of mem closure
-- statement:
--   Components of an open set contained in a chart source are relatively closed: a point
--   of `S` in the closure of a component of `S` lies in that component.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L88-L102
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Outer.lean#L88-L102

import Mathlib
import Definitions.hex_50.hex_63.Def_OneMfld_ClosureOverlap
import Definitions.hex_b5.hex_ad.Def_OneMfld_LocallyConnected
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Definitions.hex_56.hex_69.Def_OneMfld_Outer
set_option autoImplicit true
open Set
variable {M : Type*} [TopologicalSpace M]

theorem mem_connectedComponentIn_of_mem_closure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace Y]
    (φ : OpenPartialHomeomorph X Y) {S : Set X} (hS : S ⊆ φ.source) (hSo : IsOpen S)
    {x z : X} (hz : z ∈ closure (connectedComponentIn S x)) (hzS : z ∈ S) :
    z ∈ connectedComponentIn S x := by sorry
