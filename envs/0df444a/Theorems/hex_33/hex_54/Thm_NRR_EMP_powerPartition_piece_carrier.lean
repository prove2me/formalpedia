-- Prove2me | Theorems.hex_33.hex_54.Thm_NRR_EMP_powerPartition_piece_carrier
-- name    : NRR.EMP.powerPartition_piece_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:33:18.641671+00:00
-- url     : https://prove2.me/theorems/335461ed-5074-518e-9dcf-7d44f21aebd8
-- title:
--   EMP: power Partition piece carrier
-- statement:
--   The carrier of the `i`‑th piece of the canonical equal‑area power partition is the restricted
--   power cell set of the canonical normalized equal‑area weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PartitionFromPowerDiagram.lean#L59-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/PartitionFromPowerDiagram.lean#L59-L64

import Mathlib
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_3c.hex_b7.Def_NRR_EMP_PowerPartitionPieces
import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartition_piece_carrier
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n)
    (hK : 0 < K.area) (i : Fin n) :
    ((EMP.powerPartition K s hn hK).piece i : Set Plane) =
      PowerDiagram.bodyCellSet K s.pts
        (EMP.normalizedWeight K s.pts hn s.injective_pts) i := by sorry
