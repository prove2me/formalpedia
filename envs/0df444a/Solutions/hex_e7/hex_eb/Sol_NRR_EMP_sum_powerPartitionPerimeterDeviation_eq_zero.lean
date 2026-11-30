-- Prove2me | solution 1 for NRR.EMP.sum_powerPartitionPerimeterDeviation_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:37:05.213841+00:00
-- url     : https://prove2.me/submissions/5a523b6f-544f-4cee-81bd-25c4e289c4c6

import Definitions.hex_97.hex_24.Def_NRR_EMP_PartitionFromPowerDiagram
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Config n) (hn : 0 < n) (hK : 0 < K.area) :
    ∑ i, EMP.powerPartitionPerimeterDeviation K s hn hK i = 0 :=
  (EMP.powerPartition K s hn hK).sum_perimeterDeviation_eq_zero hn
end EMP
end NRR
