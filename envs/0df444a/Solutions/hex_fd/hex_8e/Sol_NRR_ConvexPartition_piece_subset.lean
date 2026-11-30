-- Prove2me | solution 1 for NRR.ConvexPartition.piece_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:03:59.573995+00:00
-- url     : https://prove2.me/submissions/28d4cdd3-4fb1-4a73-b0c0-3ad6434a67db

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_27.hex_51.Def_NRR_Partition_ConvexPartition

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.ConvexPartition
namespace NRR.ConvexPartition
theorem _root_.solution {K : Body} {n : ℕ} (P : ConvexPartition K n) (i : Fin n) :
    (P.piece i : Set E2) ⊆ (K : Set E2) :=
  P.subset i
end NRR.ConvexPartition
