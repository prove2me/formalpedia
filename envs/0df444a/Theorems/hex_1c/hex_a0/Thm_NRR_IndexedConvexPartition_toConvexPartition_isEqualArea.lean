-- Prove2me | Theorems.hex_1c.hex_a0.Thm_NRR_IndexedConvexPartition_toConvexPartition_isEqualArea
-- name    : NRR.IndexedConvexPartition.toConvexPartition_isEqualArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:19.389584+00:00
-- url     : https://prove2.me/theorems/1ca0d08e-8858-4a3b-bdc0-df0f04463af2
-- title:
--   Indexed Convex Partition: to Convex Partition is Equal Area
-- statement:
--   Conversion to `ConvexPartition` preserves equal area.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L119-L124
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L119-L124

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}

theorem NRR.IndexedConvexPartition.toConvexPartition_isEqualArea
    [Fintype ι] (P : IndexedConvexPartition K ι)
    (hP : P.IsEqualArea) :
    P.toConvexPartition.IsEqualArea := by sorry
