-- Prove2me | solution 2 for BKAR.Forest.ActiveTerminalBranchData.supportContribution_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:12.44925+00:00
-- url     : https://prove2.me/submissions/db842d71-6558-4569-849e-0bdbd3edadd3

import Mathlib
import Definitions.hex_f2.hex_c0.Def_BKAR_CubePartition_Support_Growth
import Definitions.hex_96.hex_dc.Def_BKAR_CubePartition_Support_Contribution
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveTerminalBranchData
variable {F : Forest V}
set_option maxHeartbeats 120000
theorem solution
    (data : ActiveTerminalBranchData (Forest.empty V))
    (I : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ) :
    data.supportContribution I ρ =
      Finset.sum
        ((Forest.empty V).activeEdges.attach.filter
          (fun e => (data.growth e).support = I))
        (fun e => (data.growth e).terminal.orderedContribution
          (data.growthOrder e) ρ) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
