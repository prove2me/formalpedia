-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_root_report_restore_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T13:04:29.282765+00:00
-- url     : https://prove2.me/submissions/c7f2dd0f-d4ef-4372-9e42-d238b11ad153

import Definitions.hex_68.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootReportRestore
import Theorems.hex_f9.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_ledger_frame_specification
import Theorems.hex_d4.hex_81.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_restore_specifications
import Theorems.hex_2e.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_backup_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup



private theorem rootReportImported_restore : (∀ (P pre post : OnlineProgram) (publish n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (origin : ℕ → ℕ)
    (layout : P = pre++(schedulerInitialRestoreCode pre.length publish).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (space : 3 ≤ 2^s.machine.nr 2)
    (backup : ∀ i < 3*s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) (2^s.machine.nr 2-1) 0)+1,
      s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) (2^s.machine.nr 2-1) i) =
        origin (initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 i))
    (outside : ∀ j, (∀ i < 3*s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) (2^s.machine.nr 2-1) 0)+1,
          j ≠ childDataCell i) →
      s.machine.nm (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+j)) =
        origin (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+j))),
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let count := 3*s.machine.nm (initialReportCell bits floor (2^bits-1) 0)+1
    let ticks := 12*bits+46+7*count
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = publish ∧
      t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
      t.machine.nr 63 = 2 ∧ t.machine.rm = s.machine.rm ∧ t.machine.nr 57 = s.machine.nr 57 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧
      contextBankView t.machine.nm floor bits 1 = contextBankView origin floor bits 1 ∧
      (∀ a, (∀ i < count, a ≠ initialReportCell bits floor 1 i) → t.machine.nm a = s.machine.nm a) ∧
      (∀ j ∈ ([38,41,58,61] : List ℕ), t.machine.nr j = s.machine.nr j) ∧ t.machine.rr 62 = s.machine.rr 62) :=
  scheduler_initial_restore_specifications.2.1

private theorem rootReportImported_scratchAddress : (∀ {bits scratch other : ℕ}
    (scratchFits : scratch < 2^bits) (otherFits : other < 2^bits) (distinct : scratch ≠ other)
    (a b : ℕ),
    contextAddress bits scratch a ≠ contextAddress bits other b) :=
  scheduler_initial_backup_specifications.2.1

private theorem rootReportImported_contextAddress : (∀ (bits context address : ℕ),
    address ≤ contextAddress bits context address) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

private theorem rootReportImported_noDraw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem rootReportImported_preserveBank : (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (base : t.nr 56 = s.nr 56) (bits : t.nr 2 = s.nr 2)
    (nat : contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (real : contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx),
    StoredChild regs (atContext t ctx) q) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem SchedulerSavedInitialReport.preserve {origin s t : ArithmeticState}
    (saved : SchedulerSavedInitialReport origin s)
    (width : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (natRoot : contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView s.nm (s.nr 56) (s.nr 2) 1)
    (realRoot : contextBankView t.rm (s.nr 56) (s.nr 2) 1 = contextBankView s.rm (s.nr 56) (s.nr 2) 1)
    (shadow : let slot := 2^s.nr 2-1
      contextBankView t.nm (s.nr 56) (s.nr 2) slot = contextBankView s.nm (s.nr 56) (s.nr 2) slot) :
    SchedulerSavedInitialReport origin t := by
  rw [saved.sameWidth,saved.sameFloor] at natRoot realRoot shadow
  exact ⟨width.trans saved.sameWidth,floor.trans saved.sameFloor,
    fun i hi => (congrFun shadow (childDataCell i)).trans (saved.saved i hi),
    fun j hj => (congrFun natRoot j).trans (saved.outside j hj),
    realRoot.trans saved.real⟩

private theorem SchedulerSavedInitialReport.restoreLedger
    (P pre post : OnlineProgram) (publish slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (origin root : ArithmeticState)
    (regs : List (Bool × ℕ)) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (rootParked : StoredChild regs (atContext origin 1) root)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (layout : P = pre++(schedulerInitialRestoreCode pre.length publish).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56) :
    let count := origin.nm (initialReportCell (origin.nr 2) (origin.nr 56) 1 0)
    let ticks := 12*s.machine.nr 2+46+7*(3*count+1)
    let run := onlineStep P n m 0 T ε G false S ω
    let t := run^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = publish ∧ t.machine.halted = false ∧ t.machine.nr 63 = 2 ∧
      (∃ next : SchedulerLiveLedger regs batches t.machine, next.paused = ledger.paused ∧ next.slot = ledger.slot) ∧
      StoredChild regs (atContext t.machine 1) root ∧
      SchedulerRootRestoreFrame s.machine t.machine ∧
      (optionalSchedulerDraw (schedulerDrawStates P) (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
        (fun q => popActivationTape (schedulerActiveSlot slots q)))^[ticks] (s,tapes) = (t,tapes) := by
  let count := origin.nm (initialReportCell (origin.nr 2) (origin.nr 56) 1 0)
  have savedCount : s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) (2^s.machine.nr 2-1) 0) =
      count := by
    rw [saved.sameWidth,saved.sameFloor]
    exact saved.saved 0 (by omega)
  have backup : ∀ i < 3*count+1,
      s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) (2^s.machine.nr 2-1) i) =
        origin.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 i) := by
    rw [saved.sameWidth,saved.sameFloor]; exact saved.saved
  have rootOutside : ∀ j, (∀ i < 3*count+1, j ≠ childDataCell i) →
      s.machine.nm (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+j)) =
        origin.nm (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+j)) := by
    rw [saved.sameWidth,saved.sameFloor]; exact saved.outside
  have result := rootReportImported_restore P pre post publish n m T ε G S ω s origin.nm layout
    pc live running space (by rwa [savedCount]) (by rwa [savedCount])
  dsimp only at result
  rw [savedCount] at result
  obtain ⟨status,atPublish,alive,_,width,floor,tag,real,metadataPreserved,allocation,rootBank,frame,registers,strength⟩ := result
  let ticks := 12*s.machine.nr 2+46+7*(3*count+1)
  let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
  change t.machine.rm = s.machine.rm at real
  have bitsBound : 1 < 2^s.machine.nr 2 := by omega
  have low (a : ℕ) (below : a < s.machine.nr 56) : t.machine.nm a = s.machine.nm a := by
    apply frame
    intro i _ eq
    have lower := rootReportImported_contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+childDataCell i)
    change a = contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+childDataCell i) at eq
    omega
  have apart (ctx j : ℕ) (fits : ctx < 2^s.machine.nr 2) (other : ctx ≠ 1) :
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx j =
      contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx j := by
    apply frame
    intro i _
    exact rootReportImported_scratchAddress fits bitsBound other _ _
  have output : readOutput t.machine = readOutput s.machine := by
    have countEqual := low 0 (by omega)
    simp only [readOutput,countEqual]
    apply List.map_congr_left
    intro i member
    have inside := List.mem_range.mp member
    simp [real,low (3*i+1) (by omega),low (3*i+2) (by omega),low (3*i+3) (by omega)]
  obtain ⟨restoredLedger, restoredSlot, restoredPaused, _, _, _⟩ :=
    scheduler_root_ledger_frame_specification.1 ledger width floor metadataPreserved allocation output
      (fun i _ => apart 0 i (by positivity) (by decide))
      (fun ctx fits children i => ⟨apart ctx i fits (by omega),by rw [real]⟩)
      (fun b member i => low _ (by have := metadataBelowFloor b member; omega))
  have rootNat : contextBankView t.machine.nm (origin.nr 56) (origin.nr 2) 1 =
      contextBankView origin.nm (origin.nr 56) (origin.nr 2) 1 := by
    change contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 1 =
      contextBankView origin.nm (s.machine.nr 56) (s.machine.nr 2) 1 at rootBank
    simpa only [saved.sameFloor,saved.sameWidth] using rootBank
  refine ⟨status,atPublish,alive,tag,⟨restoredLedger,restoredPaused,restoredSlot⟩,
    rootReportImported_preserveBank rootParked (floor.trans saved.sameFloor) (width.trans saved.sameWidth) rootNat
      (by rw [real]; exact saved.real),⟨width,floor,metadataPreserved,allocation,?_,?_,registers,strength⟩,?_⟩
  · intro ctx fits different i
    exact ⟨apart ctx i fits different,by rw [real]⟩
  · intro i below
    exact ⟨low i below,by rw [real]⟩
  change t = {s with machine := t.machine,work := s.work+ticks} at status
  have noDraw := congrArg (fun z : InteractionState => z.history.2.2) status
  exact rootReportImported_noDraw slots P n m T ε G S s tapes ω ticks noDraw

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

theorem solution :
  (∀ {origin s t : ArithmeticState}
    (saved : SchedulerSavedInitialReport origin s)
    (width : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (natRoot : contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView s.nm (s.nr 56) (s.nr 2) 1)
    (realRoot : contextBankView t.rm (s.nr 56) (s.nr 2) 1 = contextBankView s.rm (s.nr 56) (s.nr 2) 1)
    (shadow : let slot := 2^s.nr 2-1
      contextBankView t.nm (s.nr 56) (s.nr 2) slot = contextBankView s.nm (s.nr 56) (s.nr 2) slot),
    SchedulerSavedInitialReport origin t) ∧
  (∀ (P pre post : OnlineProgram) (publish slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (origin root : ArithmeticState)
    (regs : List (Bool × ℕ)) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (rootParked : StoredChild regs (atContext origin 1) root)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (layout : P = pre++(schedulerInitialRestoreCode pre.length publish).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56),
    let count := origin.nm (initialReportCell (origin.nr 2) (origin.nr 56) 1 0)
    let ticks := 12*s.machine.nr 2+46+7*(3*count+1)
    let run := onlineStep P n m 0 T ε G false S ω
    let t := run^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = publish ∧ t.machine.halted = false ∧ t.machine.nr 63 = 2 ∧
      (∃ next : SchedulerLiveLedger regs batches t.machine, next.paused = ledger.paused ∧ next.slot = ledger.slot) ∧
      StoredChild regs (atContext t.machine 1) root ∧
      SchedulerRootRestoreFrame s.machine t.machine ∧
      (optionalSchedulerDraw (schedulerDrawStates P) (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
        (fun q => popActivationTape (schedulerActiveSlot slots q)))^[ticks] (s,tapes) = (t,tapes)) :=
  ⟨@SchedulerSavedInitialReport.preserve, @SchedulerSavedInitialReport.restoreLedger⟩

#print axioms solution
