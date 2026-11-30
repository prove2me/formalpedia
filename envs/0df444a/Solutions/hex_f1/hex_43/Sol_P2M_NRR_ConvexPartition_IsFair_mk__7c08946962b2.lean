-- Prove2me | solution 1 for P2M_NRR_ConvexPartition_IsFair_mk__7c08946962b2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:09.349642+00:00
-- url     : https://prove2.me/submissions/736fb065-12cb-41c5-89d7-222e91c12b9c

import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition
import Definitions.hex_2e.hex_aa.Def_NRR_Partition_PerimeterVector
import Definitions.hex_59.hex_b1.Def_NRR_FairPartition_Predicates

set_option autoImplicit true
open NRR
open NRR.ConvexPartition
variable {K : Body} {n : ℕ}
namespace NRR.ConvexPartition
namespace IsFair
theorem _root_.solution {P : ConvexPartition K n}
    (hA : P.IsEqualArea) (hP : P.HasEqualPerimeter) : P.IsFair := ⟨hA, hP⟩
end IsFair
end NRR.ConvexPartition
