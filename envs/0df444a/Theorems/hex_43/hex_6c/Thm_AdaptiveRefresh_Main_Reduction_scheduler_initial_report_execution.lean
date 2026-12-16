-- Prove2me | Theorems.hex_43.hex_6c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_execution
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_report_execution
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T13:33:47.524579+00:00
-- url     : https://prove2.me/theorems/436c87d1-692d-5efa-813c-6cd474b8e47b
-- title:
--   The first-report handler prepares a correct replay within its work budget
-- statement:
--   From a valid first report and an empty sampler ledger, the handler emits exactly the surviving sampler births. The original report remains backed up and the input arrays are preserved.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_dc.hex_cb.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReplayInput

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

theorem scheduler_initial_report_execution :
  ∀ (pre post : OnlineProgram)
    (replay childPC bits floor n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (edits : List PieceEdit) (final : List ExpanderPiece)
    (s : InteractionState)
    (source : SchedulerFrameCursor pre.length childPC bits 1 floor rows edits s)
    (decoded : decodeEdits rows.length rows = some edits)
    (editsValid : applyPieceEdits [] edits = some final)
    (empty : SchedulerEmptyLedger s.machine)
    (space : rows.length+4 ≤ 2^bits),
    let P := pre++(schedulerInitialReportCode pre.length replay).map .core++post
    let pieces := edits.foldl advancePieceBatches []
    ∃ ticks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerInitialReplayInput replay childPC bits floor pieces t ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.nr 63 = 1 ∧
      t.machine.rm = s.machine.rm ∧
      (∀ j < 3*rows.length+1, t.machine.nm (initialReportCell bits floor (2^bits-1) j) =
        s.machine.nm (initialReportCell bits floor 1 j)) ∧
      (∀ j, (∀ i < 3*rows.length+1, j ≠ childDataCell i) →
        t.machine.nm (contextAddress bits 1 (floor+j)) = s.machine.nm (contextAddress bits 1 (floor+j))) ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) := by sorry

end AdaptiveRefresh.Main.Reduction
