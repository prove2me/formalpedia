-- Prove2me | Theorems.hex_09.hex_d9.Thm_NRR_ConvexPartition_piece_area_nonneg
-- name    : NRR.ConvexPartition.piece_area_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:19:28.559148+00:00
-- url     : https://prove2.me/theorems/09d9918f-6e79-58be-91de-9cc48aba9813
-- title:
--   Convex Partition: piece area nonneg
-- statement:
--   Each piece of a convex partition has nonnegative area.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/ConvexPartition.lean#L72-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Partition/ConvexPartition.lean#L72-L74

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.ConvexPartition

theorem NRR.ConvexPartition.piece_area_nonneg {K : Body} {n : ℕ} (P : ConvexPartition K n) (i : Fin n) :
    0 ≤ (P.piece i).area := by sorry
