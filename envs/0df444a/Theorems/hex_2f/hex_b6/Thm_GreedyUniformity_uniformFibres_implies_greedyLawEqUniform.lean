-- Prove2me | Theorems.hex_2f.hex_b6.Thm_GreedyUniformity_uniformFibres_implies_greedyLawEqUniform
-- name    : GreedyUniformity.uniformFibres_implies_greedyLawEqUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:50:40.15224+00:00
-- url     : https://prove2.me/theorems/2fb68d23-c38d-5652-86e4-d00cce473511
-- title:
--   Greedy Uniformity: uniform Fibres implies greedy Law Eq Uniform
-- statement:
--   The Greedy Uniformity construction uses the uniform Fibres implies greedy Law Eq Uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L302-L335
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Bridge.lean#L302-L335

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.uniformFibres_implies_greedyLawEqUniform (G : SimpleGraph V)
    (hU : UniformFibres G) :
    GreedyLawEqUniform G := by sorry
