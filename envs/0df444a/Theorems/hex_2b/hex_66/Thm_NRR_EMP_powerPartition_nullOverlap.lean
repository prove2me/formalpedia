-- Prove2me | Theorems.hex_2b.hex_66.Thm_NRR_EMP_powerPartition_nullOverlap
-- name    : NRR.EMP.powerPartition_nullOverlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:33:45.941245+00:00
-- url     : https://prove2.me/theorems/2b666729-c4bd-5ce9-990c-c865feaf07f6
-- title:
--   EMP: power Partition null Overlap
-- statement:
--   **Null overlap.** Distinct pieces of the canonical equal‑area power partition overlap only on
--   a Lebesgue‑null set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PartitionFromPowerDiagram.lean#L86-L91
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PartitionFromPowerDiagram.lean#L86-L91

import Mathlib
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartition_nullOverlap
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area)
    (i j : Fin n) (hij : i ≠ j) :
    volume (((EMP.powerPartition K s hn hK).piece i : Set Plane) ∩
      ((EMP.powerPartition K s hn hK).piece j : Set Plane)) = 0 := by sorry
