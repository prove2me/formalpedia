-- Prove2me | Theorems.hex_27.hex_14.Thm_GreedyUniformity_mixedSpider_sum_powerset_by_card
-- name    : GreedyUniformity.mixedSpider_sum_powerset_by_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:06.507154+00:00
-- url     : https://prove2.me/theorems/27142bc6-62b2-51f7-99ef-ccfc4ef3072b
-- title:
--   Greedy Uniformity: mixed Spider sum powerset by card
-- statement:
--   Subsets of the k arms group by their cardinality with binomial
--   multiplicity. This is the exact multiplicity statement used in B2.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L51-L56
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L51-L56

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_sum_powerset_by_card
    (k : ℕ) (f : ℕ → ℚ) :
    ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, f S.card =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * f j := by sorry
