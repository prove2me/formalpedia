-- Prove2me | solution 1 for BKAR.Forest.ActiveTerminalBranchData.growth_tail_order_length_eq_card_support_erase_emptyStart
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:28:37.325834+00:00
-- url     : https://prove2.me/submissions/1bd6637d-1213-4bbd-a603-0dbcd543c410

import Definitions.hex_f2.hex_c0.Def_BKAR_CubePartition_Support_Growth
import Definitions.hex_96.hex_dc.Def_BKAR_CubePartition_Support_Contribution
import Theorems.hex_ca.hex_57.Thm_BKAR_Forest_ActiveTerminalBranchData_growth_tail_order_mem_edgeSetOrders_support_erase_emptyStart
import Theorems.hex_9e.hex_5b.Thm_BKAR_Forest_length_eq_card_of_mem_edgeSetOrders
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail


set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
namespace BKAR.Forest.ActiveTerminalBranchData
theorem _root_.solution
    (data : ActiveTerminalBranchData (Forest.empty V))
    (e : {e // e ∈ (Forest.empty V).activeEdges})
    {I : ForestIndex V} (hsupport : (data.growth e).support = I) :
    (data.tail e).order.length = (I.edges.erase e.val).card :=
  length_eq_card_of_mem_edgeSetOrders
    (data.growth_tail_order_mem_edgeSetOrders_support_erase_emptyStart e
      hsupport)
end BKAR.Forest.ActiveTerminalBranchData
