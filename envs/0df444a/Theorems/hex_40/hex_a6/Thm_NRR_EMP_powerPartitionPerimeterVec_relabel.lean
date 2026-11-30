-- Prove2me | Theorems.hex_40.hex_a6.Thm_NRR_EMP_powerPartitionPerimeterVec_relabel
-- name    : NRR.EMP.powerPartitionPerimeterVec_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:36:04.073937+00:00
-- url     : https://prove2.me/theorems/40a6585a-5425-5c72-b09c-6d8c878b44fa
-- title:
--   EMP: power Partition Perimeter Vec relabel
-- statement:
--   **Power-partition perimeter-vector relabelling.** The canonical equal-area power-partition
--   perimeter vector relabels by `σ.symm`: the perimeter vector of the relabeled configuration is
--   the original perimeter vector precomposed with `σ.symm`.
--
--   This theorem is proved and is the main input to test-map equivariance.
--
--   Proof outline: expand the perimeter vector to the perimeter of the `i`-th power-partition
--   piece, whose carrier is a restricted power cell of the canonical normalized weight. By
--   `EMP.normalizedWeight_relabel` the weight of the relabeled configuration reindexes by `σ.symm`,
--   and by `PowerDiagram.bodyCellSet_relabel` the restricted cell of the relabeled configuration
--   coincides with the `σ.symm i`-th restricted cell of the original configuration. Since the planar
--   perimeter depends only on the underlying set (`NRR.Geometry.planarPerimeter_congr`),
--   the perimeters agree.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean#L82-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/TestMap/EquivarianceCore.lean#L82-L94

import Mathlib
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.powerPartitionPerimeterVec_relabel
    (K : Geometry.ConvexBody Plane) (hn : 0 < n) (hK : 0 < K.area)
    (σ : Equiv.Perm (Fin n)) (s : Config n) :
    EMP.powerPartitionPerimeterVec K (Config.relabel σ s) hn hK
      = fun i => EMP.powerPartitionPerimeterVec K s hn hK (σ.symm i) := by sorry
