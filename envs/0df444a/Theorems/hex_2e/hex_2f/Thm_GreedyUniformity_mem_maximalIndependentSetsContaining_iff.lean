-- Prove2me | Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
-- name    : GreedyUniformity.mem_maximalIndependentSetsContaining_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:46.545467+00:00
-- url     : https://prove2.me/theorems/2e2f97bd-b981-5ef3-ab10-c944fa311e40
-- title:
--   Greedy Uniformity: mem maximal Independent Sets Containing iff
-- statement:
--   The Greedy Uniformity construction uses the mem maximal Independent Sets Containing iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L34-L38
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean#L34-L38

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

theorem GreedyUniformity.mem_maximalIndependentSetsContaining_iff {y : V} {I : Finset V} :
    I ∈ maximalIndependentSetsContaining G y ↔
      IsMaximalIndependent G I ∧ y ∈ I := by sorry
