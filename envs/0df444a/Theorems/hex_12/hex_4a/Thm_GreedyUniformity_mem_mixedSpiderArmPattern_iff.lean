-- Prove2me | Theorems.hex_12.hex_4a.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_iff
-- name    : GreedyUniformity.mem_mixedSpiderArmPattern_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:56.498181+00:00
-- url     : https://prove2.me/theorems/124a0d8f-2d0a-5dbc-9df9-c4e79ac06743
-- title:
--   Greedy Uniformity: mem mixed Spider Arm Pattern iff
-- statement:
--   The Greedy Uniformity construction uses the mem mixed Spider Arm Pattern iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L128-L133
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L128-L133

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

theorem GreedyUniformity.mem_mixedSpiderArmPattern_iff
    (order : List (MixedSpiderVertex k l)) (i : Fin k) :
    i ∈ mixedSpiderArmPattern order ↔
      Precedes order (inner i) (outer i) := by sorry
