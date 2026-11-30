-- Prove2me | Theorems.hex_17.hex_06.Thm_NRR_IndexedConvexPartition_castBody_isEqualArea
-- name    : NRR.IndexedConvexPartition.castBody_isEqualArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:42.119066+00:00
-- url     : https://prove2.me/theorems/17065eb4-3d84-4908-ad2d-1639b7279950
-- title:
--   Indexed Convex Partition: cast Body is Equal Area
-- statement:
--   Equal area is invariant under changing only the ambient body by equality.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L61-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/IndexedPartition.lean#L61-L65

import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
import Definitions.hex_ad.hex_d1.Def_NRR_PrimeRefinement_IndexedPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.IndexedConvexPartition
variable {K L : Body} {ι κ : Type*}

theorem NRR.IndexedConvexPartition.castBody_isEqualArea
    (h : K = L) (P : IndexedConvexPartition K ι) :
    (P.castBody h).IsEqualArea ↔ P.IsEqualArea := by sorry
