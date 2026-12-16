-- Prove2me | Theorems.hex_2e.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_backup_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_backup_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:44:01.075144+00:00
-- url     : https://prove2.me/theorems/2ef82a65-b695-5e7b-a6fb-5fb5dee503dd
-- title:
--   The scheduler saves and can restore the original first report without touching other contexts
-- statement:
--   The backup block copies exactly the report's natural fields to its reserved scratch context, preserving the other memory, the real bank and the registers required for replay.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell initialReportUnitRow from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialBackup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialReportAddresses from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_backup_specifications :
  (∀ {bits next rows j : ℕ}
    (headroom : next+rows+3 ≤ 2^bits) (used : j < rows),
    let capacity := 2^bits
    let flags := capacity-3-j
    next < flags ∧ flags < capacity-2 ∧ capacity-2 < capacity-1 ∧ capacity-1 < capacity) ∧
  (∀ {bits scratch other : ℕ}
    (scratchFits : scratch < 2^bits) (otherFits : other < 2^bits) (distinct : scratch ≠ other)
    (a b : ℕ),
    contextAddress bits scratch a ≠ contextAddress bits other b) ∧
  (∀ (bits floor slot i : ℕ),
    initialReportCell bits floor slot 0+(2*2^bits)*i = initialReportCell bits floor slot i) ∧
  (∀ (bits slot i : ℕ) (fits : slot < 2^bits),
    contextAddress bits slot i % 2^bits = slot) ∧
  (∀ (s t : ArithmeticState) (childPC scratch : ℕ)
    (sameBits : t.nr 2 = s.nr 2) (sameFloor : t.nr 56 = s.nr 56)
    (root : s.nr 1 = 1) (readSlot : t.nr 1 = scratch)
    (copied : ∀ i < 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 0)+1,
      t.nm (initialReportCell (s.nr 2) (s.nr 56) scratch i) =
        s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 i)),
    (readOutput (activeChildState t childPC)).map initialReportUnitRow =
      (readOutput (activeChildState s childPC)).map initialReportUnitRow) ∧
  (∀ (s : ArithmeticState) (src dst : ℕ)
    (pc : s.pc = 0) (live : s.halted = false)
    (srcFits : src < 2^s.nr 2) (dstFits : dst < 2^s.nr 2) (different : src ≠ dst)
    (source : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) src 0)
    (target : s.nr 25 = initialReportCell (s.nr 2) (s.nr 56) dst 0)
    (width : s.nr 12 = 2*2^s.nr 2),
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    t.pc = schedulerInitialCopyFields.length ∧ t.halted = false ∧
      (∀ i < s.nr 30, t.nm (initialReportCell (s.nr 2) (s.nr 56) dst i) =
        s.nm (initialReportCell (s.nr 2) (s.nr 56) src i)) ∧
      (∀ a, (∀ i < s.nr 30, a ≠ initialReportCell (s.nr 2) (s.nr 56) dst i) → t.nm a = s.nm a) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ∉ ([8,9,13,25,28,30] : List ℕ) → t.nr a = s.nr a) ∧ t.nr 9 = 1) ∧
  (∀ (s : ArithmeticState) (original : ℕ → ℕ) (scratch : ℕ)
    (pc : s.pc = 0) (live : s.halted = false)
    (scratchFits : scratch < 2^s.nr 2) (rootFits : 1 < 2^s.nr 2) (distinct : scratch ≠ 1)
    (source : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) scratch 0)
    (target : s.nr 25 = initialReportCell (s.nr 2) (s.nr 56) 1 0)
    (width : s.nr 12 = 2*2^s.nr 2)
    (backup : ∀ i < s.nr 30,
      s.nm (initialReportCell (s.nr 2) (s.nr 56) scratch i) =
        original (initialReportCell (s.nr 2) (s.nr 56) 1 i))
    (outside : ∀ j, (∀ i < s.nr 30, j ≠ childDataCell i) →
      s.nm (contextAddress (s.nr 2) 1 (s.nr 56+j)) = original (contextAddress (s.nr 2) 1 (s.nr 56+j))),
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView original (s.nr 56) (s.nr 2) 1) ∧
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (root : s.nr 1 = 1)
    (width : s.nr 12 = 2*2^s.nr 2)
    (cursor : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) 1 1)
    (room : 3 ≤ 2^s.nr 2),
    let t := (arithmeticStep initialReportAddresses)^[4*s.nr 2+14] s
    t.pc = initialReportAddresses.length ∧ t.halted = false ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      t.nr 52 = 2^s.nr 2-2 ∧ t.nr 53 = 2^s.nr 2-3 ∧
      t.nr 54 = initialReportCell (s.nr 2) (s.nr 56) 1 0 ∧
      t.nr 51 = initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j = 1 ∨ j = 2 ∨ j = 12 ∨ 14 ≤ j →
        j ≠ 51 → j ≠ 52 → j ≠ 53 → j ≠ 54 → t.nr j = s.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialBackup post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (root : s.machine.nr 1 = 1) (width : s.machine.nr 12 = 2*2^s.machine.nr 2)
    (cursor : s.machine.nr 28 = initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 1)
    (space : 3 ≤ 2^s.machine.nr 2),
    let ticks := 4*s.machine.nr 2+24+7*(3*s.machine.nr 60+1)
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let scratch := 2^bits-1
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+initialBackup.length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 12 = s.machine.nr 12 ∧
      t.machine.nr 56 = floor ∧ t.machine.nr 28 = s.machine.nr 28 ∧
      t.machine.nr 52 = scratch-1 ∧ t.machine.nr 53 = scratch-2 ∧ t.machine.nr 55 = s.machine.nr 60 ∧
      (∀ i < 3*s.machine.nr 60+1, t.machine.nm (initialReportCell bits floor scratch i) =
        s.machine.nm (initialReportCell bits floor 1 i)) ∧
      (∀ ctx < 2^bits, ctx ≠ scratch → ∀ i,
        t.machine.nm (contextAddress bits ctx (floor+i)) = s.machine.nm (contextAddress bits ctx (floor+i))) ∧
      t.machine.rm = s.machine.rm ∧
      t.machine.nr 9 = 1 ∧ t.machine.nr 51 = initialReportCell bits floor scratch 0 ∧
      t.machine.nr 54 = initialReportCell bits floor 1 0 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.nr 60 = s.machine.nr 60 ∧
      (∀ a, (∀ i < 3*s.machine.nr 60+1, a ≠ initialReportCell bits floor scratch i) →
        t.machine.nm a = s.machine.nm a)) := by sorry

end AdaptiveRefresh.Main.Reduction
