-- Prove2me | Theorems.hex_43.hex_5c.Thm_GreedyUniformity_bias_eq_zero_iff_greedyLawEqUniform
-- name    : GreedyUniformity.bias_eq_zero_iff_greedyLawEqUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:52:12.125839+00:00
-- url     : https://prove2.me/theorems/435c9361-87f0-5b6a-9708-65c9944f9344
-- title:
--   Greedy Uniformity: bias eq zero iff greedy Law Eq Uniform
-- statement:
--   The Greedy Uniformity construction uses the bias eq zero iff greedy Law Eq Uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L373-L409
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L373-L409

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.bias_eq_zero_iff_greedyLawEqUniform (G : SimpleGraph V) :
    bias G = 0 ↔ GreedyLawEqUniform G := by sorry
