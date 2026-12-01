-- Prove2me | Theorems.hex_41.hex_8a.Thm_GreedyUniformity_mixedSpiderCenterFormula_eq_powerset_average
-- name    : GreedyUniformity.mixedSpiderCenterFormula_eq_powerset_average
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:05:59.873017+00:00
-- url     : https://prove2.me/theorems/418afc75-8e45-59fe-9131-702c582413aa
-- title:
--   Greedy Uniformity: mixed Spider Center Formula eq powerset average
-- statement:
--   The centre formula can equivalently be written as an average over all
--   2^k arm patterns. This is the finite form most convenient for the order proof.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L67-L79
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L67-L79

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderCenterFormula_eq_powerset_average
    (k l : ℕ) :
    mixedSpiderCenterFormula k l =
      (1 / (mixedSpiderN k : ℚ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          1 / (mixedSpiderDenom l S.card : ℚ) := by sorry
