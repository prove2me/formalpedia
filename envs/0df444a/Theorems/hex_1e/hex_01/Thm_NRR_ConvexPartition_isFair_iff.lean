-- Prove2me | Theorems.hex_1e.hex_01.Thm_NRR_ConvexPartition_isFair_iff
-- name    : NRR.ConvexPartition.isFair_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:38:42.710122+00:00
-- url     : https://prove2.me/theorems/1e01c247-98aa-54a5-af32-ccb37d3321ff
-- title:
--   Convex Partition: is Fair iff
-- statement:
--   Unfolding lemma: `IsFair` is exactly the conjunction of equal area and equal perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean#L40-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/FairPartition/Predicates.lean#L40-L41

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates
set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}

theorem NRR.ConvexPartition.isFair_iff {P : ConvexPartition K n} :
    P.IsFair ↔ P.IsEqualArea ∧ P.HasEqualPerimeter := by sorry
