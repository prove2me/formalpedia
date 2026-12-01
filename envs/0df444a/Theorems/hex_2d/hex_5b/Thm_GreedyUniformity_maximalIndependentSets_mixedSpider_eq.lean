-- Prove2me | Theorems.hex_2d.hex_5b.Thm_GreedyUniformity_maximalIndependentSets_mixedSpider_eq
-- name    : GreedyUniformity.maximalIndependentSets_mixedSpider_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:05:37.666356+00:00
-- url     : https://prove2.me/theorems/2d5b12fb-a267-58cf-9d2b-8afd2c2b1618
-- title:
--   Greedy Uniformity: maximal Independent Sets mixed Spider eq
-- statement:
--   The maximal independent sets are one centre set plus one non-centre set
--   for every subset of the k arms.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L207-L216
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L207-L216

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.maximalIndependentSets_mixedSpider_eq
    (hl : 0 < l) :
    maximalIndependentSets (mixedSpider k l) =
      insert (mixedSpiderCenterSet k l)
        ((Finset.univ : Finset (Finset (Fin k))).map
          (mixedSpiderNoncenterEmbedding (k := k) (l := l))) := by sorry
