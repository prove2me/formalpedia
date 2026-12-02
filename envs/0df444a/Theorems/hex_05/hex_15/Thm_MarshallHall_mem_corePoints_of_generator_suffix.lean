-- Prove2me | Theorems.hex_05.hex_15.Thm_MarshallHall_mem_corePoints_of_generator_suffix
-- name    : MarshallHall.mem_corePoints_of_generator_suffix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:55:06.650273+00:00
-- url     : https://prove2.me/theorems/0515be91-aaee-533c-bc36-c65a4c16ea10
-- title:
--   Marshall Hall: mem core Points of generator suffix
-- statement:
--   The Marshall Hall construction uses the mem core Points of generator suffix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L141-L146
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L141-L146

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]

theorem MarshallHall.mem_corePoints_of_generator_suffix [DecidableEq (FreeGroup α)]
    {S : Finset (FreeGroup α)} {g s : FreeGroup α} {u : List (α × Bool)}
    (hs : s ∈ S) (hu : u ∈ List.tails s.toWord)
    {x : FreeGroup α} (hx : x ∈ actionStates u) : x ∈ corePoints S g := by sorry
