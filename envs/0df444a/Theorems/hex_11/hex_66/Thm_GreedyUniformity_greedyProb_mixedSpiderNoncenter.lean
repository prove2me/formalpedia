-- Prove2me | Theorems.hex_11.hex_66.Thm_GreedyUniformity_greedyProb_mixedSpiderNoncenter
-- name    : GreedyUniformity.greedyProb_mixedSpiderNoncenter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:59.105946+00:00
-- url     : https://prove2.me/theorems/11665b65-8532-5ccd-92f1-24938061ef97
-- title:
--   Greedy Uniformity: greedy Prob mixed Spider Noncenter
-- statement:
--   Frozen B2, non-centre part: every specific maximal independent set of
--   type j has probability (l+2j)/(2^k(l+2j+1)).
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderProbability.lean#L53-L75
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderProbability.lean#L53-L75

module
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}

theorem GreedyUniformity.greedyProb_mixedSpiderNoncenter
    (hl : 0 < l) (S : Finset (Fin k)) :
    greedyProb (mixedSpider k l)
        (mixedSpiderNoncenterSet (l := l) S) =
      mixedSpiderNoncenterFormula k l S.card := by sorry
