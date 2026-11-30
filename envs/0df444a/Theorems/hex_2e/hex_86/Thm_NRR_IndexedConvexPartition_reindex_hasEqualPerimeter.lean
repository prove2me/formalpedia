-- Prove2me | Theorems.hex_2e.hex_86.Thm_NRR_IndexedConvexPartition_reindex_hasEqualPerimeter
-- name    : NRR.IndexedConvexPartition.reindex_hasEqualPerimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:13.179608+00:00
-- url     : https://prove2.me/theorems/2e8669ff-63bd-5a99-9bb6-3b07f4204ab5
-- title:
--   Indexed Convex Partition: reindex has Equal Perimeter
-- statement:
--   Equal perimeter is preserved by reindexing.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L111-L116
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L111-L116

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}

theorem NRR.IndexedConvexPartition.reindex_hasEqualPerimeter
    (P : IndexedConvexPartition K ι) (e : κ ≃ ι)
    (hP : P.HasEqualPerimeter) :
    (P.reindex e).HasEqualPerimeter := by sorry
