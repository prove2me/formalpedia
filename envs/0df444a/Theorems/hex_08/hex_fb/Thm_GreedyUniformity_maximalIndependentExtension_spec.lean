-- Prove2me | Theorems.hex_08.hex_fb.Thm_GreedyUniformity_maximalIndependentExtension_spec
-- name    : GreedyUniformity.maximalIndependentExtension_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:07.453772+00:00
-- url     : https://prove2.me/theorems/08fb2b25-c6f1-5da1-aa6c-e9968cbf092b
-- title:
--   Greedy Uniformity: maximal Independent Extension spec
-- statement:
--   The Greedy Uniformity construction uses the maximal Independent Extension spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L77-L84
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean#L77-L84

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.maximalIndependentExtension_spec (G : SimpleGraph V)
    {S J : Finset V} (hJS : J ⊆ S) (hJ : IsIndependent G J) :
    IsMaximalIndependentOn G S (maximalIndependentExtension G S J) ∧
      J ⊆ maximalIndependentExtension G S J := by sorry
