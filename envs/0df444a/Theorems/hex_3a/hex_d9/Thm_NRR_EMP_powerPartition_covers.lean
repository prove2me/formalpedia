-- Prove2me | Theorems.hex_3a.hex_d9.Thm_NRR_EMP_powerPartition_covers
-- name    : NRR.EMP.powerPartition_covers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:33:51.086569+00:00
-- url     : https://prove2.me/theorems/3ad92c0b-04da-5c40-baa2-c0518784adca
-- title:
--   EMP: power Partition covers
-- statement:
--   **Cover.** The pieces of the canonical equal‑area power partition cover `K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PartitionFromPowerDiagram.lean#L79-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PartitionFromPowerDiagram.lean#L79-L82

import Mathlib
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartition_covers
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) :
    (K : Set Plane) ⊆ ⋃ i, ((EMP.powerPartition K s hn hK).piece i : Set Plane) := by sorry
