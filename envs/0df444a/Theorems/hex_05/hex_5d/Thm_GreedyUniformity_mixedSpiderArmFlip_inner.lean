-- Prove2me | Theorems.hex_05.hex_5d.Thm_GreedyUniformity_mixedSpiderArmFlip_inner
-- name    : GreedyUniformity.mixedSpiderArmFlip_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:15.093701+00:00
-- url     : https://prove2.me/theorems/055de0c5-bef5-5360-8df1-fb3038c5c38a
-- title:
--   Greedy Uniformity: mixed Spider Arm Flip inner
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Arm Flip inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L112-L115
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderCount.lean#L112-L115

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

theorem GreedyUniformity.mixedSpiderArmFlip_inner
    (D : Finset (Fin k)) (i : Fin k) :
    mixedSpiderArmFlip (l := l) D (inner i) =
      if i ∈ D then outer i else inner i := by sorry
