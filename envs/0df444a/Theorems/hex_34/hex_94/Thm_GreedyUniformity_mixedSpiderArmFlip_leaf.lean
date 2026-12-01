-- Prove2me | Theorems.hex_34.hex_94.Thm_GreedyUniformity_mixedSpiderArmFlip_leaf
-- name    : GreedyUniformity.mixedSpiderArmFlip_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:56.345498+00:00
-- url     : https://prove2.me/theorems/34940b30-2231-5741-adde-b03f939a047e
-- title:
--   Greedy Uniformity: mixed Spider Arm Flip leaf
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Arm Flip leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L108-L110
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L108-L110

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderArmFlip_leaf
    (D : Finset (Fin k)) (r : Fin l) :
    mixedSpiderArmFlip (l := l) D (leaf r) = leaf r := by sorry

attribute [defeq] GreedyUniformity.mixedSpiderArmFlip_leaf
