-- Prove2me | Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
-- name    : GreedyUniformity.mem_pendantLeaves_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:49.062537+00:00
-- url     : https://prove2.me/theorems/39e14da6-7aa4-56f8-86bd-58113b8d629d
-- title:
--   Greedy Uniformity: mem pendant Leaves iff
-- statement:
--   The Greedy Uniformity construction uses the mem pendant Leaves iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L46-L48
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L46-L48

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
public import Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.mem_pendantLeaves_iff {y z w : V} :
    w ∈ pendantLeaves G y z ↔ w ≠ z ∧ G.Adj y w := by sorry
