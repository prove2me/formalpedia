-- Prove2me | Theorems.hex_1b.hex_ba.Thm_GreedyUniformity_pendantLeaves_unique_neighbor
-- name    : GreedyUniformity.pendantLeaves_unique_neighbor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:54:06.875606+00:00
-- url     : https://prove2.me/theorems/1bba7f5d-ab7f-5291-b2c6-d371a1324e52
-- title:
--   Greedy Uniformity: pendant Leaves unique neighbor
-- statement:
--   The Greedy Uniformity construction uses the pendant Leaves unique neighbor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L82-L88
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L82-L88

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

theorem GreedyUniformity.pendantLeaves_unique_neighbor {y z w t : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hw : w ∈ pendantLeaves G y z) (hwt : G.Adj w t) :
    t = y := by sorry
