-- Prove2me | Theorems.hex_26.hex_45.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_collect_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_collect_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T12:36:58.358521+00:00
-- url     : https://prove2.me/theorems/26452698-753e-50a5-8d9d-c7a49402e32b
-- title:
--   The initialized scheduler scans the full first report within the charged work bound
-- statement:
--   After the scan, the scratch directory and deletion flags describe exactly the surviving pieces, the preserved report remains intact, and the next instruction is the emission setup.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialIncarnation from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialRemoval from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialErase from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialCreation from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_collect_specifications :
  ∀ (P pre post removePre removePost erasePre erasePost birthPre birthPost : OnlineProgram)
    (finish childPC bits floor limit n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (edits : List PieceEdit)
    (final : List ExpanderPiece) (s : InteractionState)
    (parser : P = pre++(schedulerEditDispatchCode pre.length finish removePre.length erasePre.length birthPre.length).map .core++post)
    (remove : P = removePre++(initialRemoval removePre.length pre.length).map .core++removePost)
    (erase : P = erasePre++(initialErase erasePre.length pre.length).map .core++erasePost)
    (birth : P = birthPre++(initialCreation birthPre.length pre.length).map .core++birthPost)
    (space : limit+4 ≤ 2^bits)
    (ready : InitialCollectCursor pre.length childPC bits floor limit rows {} [] edits final s),
    ∃ ticks ≤ (8*bits+54)*edits.length+2,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      let book := edits.foldl InitialReportBook.step {}
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = finish ∧ t.machine.halted = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧ t.machine.nr 12 = 2*2^bits ∧
      t.machine.nr 52 = 2^bits-2 ∧ t.machine.nr 53 = initialIncarnation bits book.next ∧
      t.machine.nr 9 = 1 ∧ t.machine.nr 51 = initialReportCell bits floor (2^bits-1) 0 ∧
      t.machine.nr 54 = initialReportCell bits floor 1 0 ∧ t.machine.nr 55 = rows.length ∧
      (∀ i < 3*rows.length+1,
        t.machine.nm (initialReportCell bits floor (2^bits-1) i) = t.machine.nm (initialReportCell bits floor 1 i)) ∧
      InitialScanMemory bits floor limit book t.machine.nm ∧
      book.recover.map PieceBatch.checkpoint = final ∧ book.inBounds ∧ book.next ≤ limit+1 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
      (∀ a, (a % 2^bits < 2^bits-2-limit ∨ a < floor) → t.machine.nm a = s.machine.nm a) := by sorry

end AdaptiveRefresh.Main.Reduction
