-- Prove2me | Theorems.hex_3d.hex_71.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_collect_step_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_collect_step_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T12:10:20.686946+00:00
-- url     : https://prove2.me/theorems/3d7127b2-ce4c-5486-a949-a74d04fc765d
-- title:
--   The initial report dispatcher consumes each header and runs the matching scan handler
-- statement:
--   The scan decodes each edit, records creation and removal stamps, and reaches the continuation when the report is exhausted.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1050000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private scanEditTag from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
open private scanEditKey from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
open private initialCreation from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRemoval from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_collect_step_specifications :
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialCreation pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1),
    let ticks := 8*s.machine.nr 2+28
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
      t.machine.nr 53 = s.machine.nr 53-1 ∧
      t.machine.nm = Function.update s.machine.nm address (s.machine.nr 53) ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → j ≠ 48 → j ≠ 53 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialRemoval pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+14
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧ t.machine.nr 1 = s.machine.nr 1 ∧
      t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nm = Function.update s.machine.nm address 0 ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram)
    (finish remove erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (edit::rest) s),
    let i := rows.length-frameRecordCount (edit::rest)
    let ticks := 2+(if scanEditTag edit = 2 then 14 else 8)+
      (if scanEditTag edit = 0 then 4 else if scanEditTag edit = 1 then 6 else 10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = (match edit with | .remove _ => remove | .eraseEdge _ _ => erase | .create _ _ _ => birth) ∧
      t.machine.nr 27 = scanEditKey edit ∧ t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      (match edit with
       | .remove _ => t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)
       | .eraseEdge _ id => t.machine.nr 15 = id ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)
       | .create _ labels edges => t.machine.nr 10 = labels.length ∧ t.machine.nr 11 = edges.length ∧
          t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1))) ∧
  (∀ (P pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := finish,nr := Function.update s.machine.nr 8 0},work := s.work+2}) := by sorry

end AdaptiveRefresh.Main.Reduction
