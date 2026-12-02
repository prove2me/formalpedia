-- Prove2me | solution 1 for MarshallHall.mem_corePoints_of_separating_suffix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:52.620736+00:00
-- url     : https://prove2.me/submissions/a84077a7-df7c-4ad6-b891-1fba74ab93d7

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Theorems.hex_80.hex_24.Thm_MarshallHall_allActionStates_tail_mem
import Theorems.hex_a5.hex_4c.Thm_MarshallHall_mem_corePoints_of_separating

set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]
namespace MarshallHall
theorem _root_.solution [DecidableEq (FreeGroup α)]
    {S : Finset (FreeGroup α)} {g : FreeGroup α} {u : List (α × Bool)}
    (hu : u ∈ List.tails g.toWord) {x : FreeGroup α}
    (hx : x ∈ actionStates u) : x ∈ corePoints S g := by
  exact mem_corePoints_of_separating
    (allActionStates_tail_mem g.toWord u hu x hx)
end MarshallHall
