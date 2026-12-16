-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_restore_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T12:12:05.365368+00:00
-- url     : https://prove2.me/submissions/66978e31-685c-414f-9010-83520b8eb7b1

import Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
import Theorems.hex_2e.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_backup_specifications
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialOutputFinish from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialReportAddresses from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRestorePointers from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRestoreCount from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRestoreSetup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRestoreBody from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

private theorem initialRestoreImported_schedulerInitialCopy_report : (∀ (s : ArithmeticState) (src dst : ℕ)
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
      (∀ a, a ∉ ([8,9,13,25,28,30] : List ℕ) → t.nr a = s.nr a) ∧ t.nr 9 = 1) :=
  scheduler_initial_backup_specifications.2.2.2.2.2.1

private theorem initialRestoreImported_schedulerInitialCopy_root_restored : (∀ (s : ArithmeticState) (original : ℕ → ℕ) (scratch : ℕ)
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
    contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView original (s.nr 56) (s.nr 2) 1) :=
  scheduler_initial_backup_specifications.2.2.2.2.2.2.1

private theorem initialRestoreImported_initialReportAddresses_correct : (∀ (s : ArithmeticState)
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
        j ≠ 51 → j ≠ 52 → j ≠ 53 → j ≠ 54 → t.nr j = s.nr j)) :=
  scheduler_initial_backup_specifications.2.2.2.2.2.2.2.1

private theorem initialRestoreImported_arithmeticRun_preserves_register : (∀ {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r),
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r) :=
  scheduler_birth_install_specifications.1

private theorem initialRestoreImported_birthRunBlocks : (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) :=
  scheduler_online_block_specifications.2.2.2.2.2

private theorem initialRestoreImported_contextFrameStart_correct : (∀ (s : ArithmeticState) (pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 4*s.nr 2+6
    let t := (arithmeticStep contextFrameStartCode)^[2*ticks+8] s
    t.pc = 26 ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s pc)).length ∧
      t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j)) :=
  scheduler_edit_dispatch_specifications.2.1

private theorem initialRestoreImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

private theorem initialRestoreImported_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem initialRestoreImported_schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem three_mul (n : ℕ) : 3*n = n+n+n := by omega

private theorem initialOutputFinish_online (P pre post : OnlineProgram) (replay n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialOutputFinish replay).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let r := Function.update (Function.update (Function.update (Function.update (Function.update s.machine.nr
      28 (s.machine.nr 54+s.machine.nr 12)) 8 0) 60 (s.machine.nr 62)) 63 1) 1 1
    let q := {s.machine with pc := replay,nr := r,nm := Function.update s.machine.nm (s.machine.nr 54) (s.machine.nr 62)}
    (onlineStep P n m 0 T ε G false S ω)^[7] s = {s with machine := q,work := s.work+7} := by
  let core := initialOutputFinish replay
  let code := List.replicate pre.length ArithmeticInstruction.halt++core
  have fetch (i : ℕ) (inside : i < 7) : code[pre.length+i]? = core[i]? := by
    rw [List.getElem?_append_right (by simp [code]),List.length_replicate,Nat.add_sub_cancel_left]
  have fetchFirst : code[pre.length]? = some (.natStore 54 62) := by
    have read := fetch 0 (by decide)
    rw [Nat.add_zero] at read
    exact read
  have executed : (arithmeticStep code)^[7] s.machine =
      {s.machine with
        pc := replay
        nr := Function.update (Function.update (Function.update (Function.update (Function.update s.machine.nr
           28 (s.machine.nr 54+s.machine.nr 12)) 8 0) 60 (s.machine.nr 62)) 63 1) 1 1
        nm := Function.update s.machine.nm (s.machine.nr 54) (s.machine.nr 62)} := by
    simp [arithmeticStep,Function.iterate_succ_apply',pc,live,core,initialOutputFinish,
      fetchFirst,fetch 1 (by decide),fetch 2 (by decide),fetch 3 (by decide),fetch 4 (by decide),
      fetch 5 (by decide),fetch 6 (by decide),Nat.add_assoc]
  have inside : ((arithmeticStep code)^[7] s.machine).halted = false := by rw [executed]; exact live
  have online := initialRestoreImported_schedulerAbsoluteCore_run pre post core n m T ε G S ω s 7 running inside
  simpa only [core,← layout,code,executed] using online

private theorem initialRestoreSetup_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (space : 3 ≤ 2^s.nr 2) :
    let ticks := 12*s.nr 2+41
    let bits := s.nr 2
    let floor := s.nr 56
    let backup := initialReportCell bits floor (2^bits-1) 0
    let origin := initialReportCell bits floor 1 0
    let t := (arithmeticStep initialRestoreSetup)^[ticks] s
    t.pc = initialRestoreSetup.length ∧ t.halted = false ∧ t.nr 1 = 1 ∧
      t.nr 2 = bits ∧ t.nr 56 = floor ∧ t.nr 12 = 2*2^bits ∧ t.nr 25 = origin ∧
      t.nr 28 = backup ∧ t.nr 30 = 3*s.nm backup+1 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 57 = s.nr 57 ∧ t.nr 59 = s.nr 59 := by
  let first : List ArithmeticInstruction := [.natConst 1 1]
  have firstLength : first.length = 1 := rfl
  have frameLength : contextFrameStartCode.length = 26 := rfl
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 1 1}
  have setRoot : (arithmeticStep first)^[1] s = shiftPC 1 u := by
    simp [first,u,shiftPC,arithmeticStep,Function.iterate_one,pc,live]
  have resetRoot : {shiftPC 1 u with pc := 0} = u := rfl
  let dt := 2*(4*s.nr 2+6)+8
  let root := (arithmeticStep contextFrameStartCode)^[dt] u
  obtain ⟨rootPc,rootLive,_,rootCursor,stride,nat,real,_,control⟩ :=
    initialRestoreImported_contextFrameStart_correct u 0 rfl live
  change root.pc = 26 at rootPc
  change root.halted = false at rootLive
  change root.nr 28 = physicalChildCell u 1 at rootCursor
  change root.nr 12 = 2*2^s.nr 2 at stride
  have rootSlot : root.nr 1 = 1 := (control 1 (by decide) (by decide) (by decide)).trans (by simp [u])
  have width : root.nr 2 = s.nr 2 := (control 2 (by decide) (by decide) (by decide)).trans rfl
  have floor : root.nr 56 = s.nr 56 := (control 56 (by decide) (by decide) (by decide)).trans rfl
  let front := first++contextFrameStartCode.map (relocateBranch 1)
  have frontLength : front.length = 27 := rfl
  have frame : (arithmeticStep front)^[dt+1] s = shiftPC 1 root := by
    have h := initialRestoreImported_birthRunBlocks first contextFrameStartCode [] s 1 dt (by rw [setRoot]; exact live)
      (by rw [setRoot]; rfl) (by simpa only [setRoot,resetRoot] using rootLive)
    simpa only [List.append_nil,setRoot,resetRoot,firstLength,front] using h
  let v : ArithmeticState := {root with pc := 0}
  have resetFrame : {shiftPC 1 root with pc := 0} = v := rfl
  have vWidth : v.nr 2 = s.nr 2 := width
  have vFloor : v.nr 56 = s.nr 56 := floor
  let addressTime := 4*s.nr 2+14
  let q := (arithmeticStep initialReportAddresses)^[addressTime] v
  have addressed := initialRestoreImported_initialReportAddresses_correct v rfl rootLive rootSlot
    (by change root.nr 12 = 2*2^v.nr 2; rw [vWidth]; exact stride)
    (by
      change root.nr 28 = _
      rw [rootCursor,vWidth,vFloor]
      rfl)
    (by rwa [vWidth])
  simp only [vWidth,vFloor] at addressed
  obtain ⟨qPc,qLive,zero,one,_,_,target,source,mem,rm,_,keep⟩ := addressed
  change q.pc = initialReportAddresses.length at qPc
  change q.halted = false at qLive
  have link : (arithmeticStep initialRestorePointers)^[addressTime+(dt+1)] s =
      shiftPC front.length q := by
    have h := initialRestoreImported_birthRunBlocks front initialReportAddresses [] s (dt+1) addressTime
      (by rw [frame]; exact rootLive)
      (by rw [frame,frontLength]; change 1+root.pc = 27; rw [rootPc])
      (by simpa only [frame,resetFrame] using qLive)
    simpa only [initialRestorePointers,front,first,List.append_nil,frontLength,frameLength,frame,resetFrame] using h
  let z : ArithmeticState := {q with pc := 0}
  have resetPointers : {shiftPC front.length q with pc := 0} = z := rfl
  let after := (arithmeticStep initialRestoreCount)^[6] z
  have count : after.pc = initialRestoreCount.length ∧ after.halted = false ∧
      after.nr 1 = 1 ∧ after.nr 2 = s.nr 2 ∧ after.nr 56 = s.nr 56 ∧
      after.nr 12 = 2*2^s.nr 2 ∧ after.nr 25 = initialReportCell (s.nr 2) (s.nr 56) 1 0 ∧
      after.nr 28 = initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0 ∧
      after.nr 30 = 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0)+1 ∧
      after.nm = s.nm ∧ after.rm = s.rm ∧ after.nr 57 = s.nr 57 ∧ after.nr 59 = s.nr 59 := by
    change q.nr 8 = 0 at zero
    change q.nr 9 = 1 at one
    change q.nr 54 = initialReportCell (s.nr 2) (s.nr 56) 1 0 at target
    change q.nr 51 = initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0 at source
    have active : q.nr 1 = 1 := (keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rootSlot
    have bits : q.nr 2 = s.nr 2 := (keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans width
    have offset : q.nr 56 = s.nr 56 := (keep 56 (by decide) (by decide) (by decide) (by decide) (by decide)).trans floor
    have step : q.nr 12 = 2*2^s.nr 2 := (keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans stride
    have metadataPreserved : q.nr 57 = s.nr 57 := (keep 57 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((control 57 (by decide) (by decide) (by decide)).trans rfl)
    have next : q.nr 59 = s.nr 59 := (keep 59 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((control 59 (by decide) (by decide) (by decide)).trans rfl)
    have memory : q.nm = s.nm := mem.trans nat
    have realBank : q.rm = s.rm := rm.trans real
    simp [after,z,initialRestoreCount,arithmeticStep,Function.iterate_succ_apply',qLive,zero,one,
      source,target,active,bits,offset,step,memory,realBank,metadataPreserved,next,three_mul,Nat.add_assoc]
  obtain ⟨pos,alive,slot,bits,offset,step,target,source,cells,memory,realBank,metadataPreserved,next⟩ := count
  have frontPos : ((arithmeticStep initialRestorePointers)^[addressTime+(dt+1)] s).pc = initialRestorePointers.length := by
    rw [link]
    change front.length + q.pc = initialRestorePointers.length
    rw [qPc]
    simp only [initialRestorePointers,front,List.length_append,List.length_map,firstLength,frameLength,first,List.length_cons,List.length_nil]
  have executes :
      (arithmeticStep initialRestoreSetup)^[6+(addressTime+(dt+1))] s =
        shiftPC initialRestorePointers.length after := by
    have h := initialRestoreImported_birthRunBlocks initialRestorePointers initialRestoreCount [] s (addressTime+(dt+1)) 6
      (by rw [link]; exact qLive) frontPos (by simpa only [link,resetPointers] using alive)
    have linear : initialRestoreCount.map (relocateBranch initialRestorePointers.length) = initialRestoreCount := rfl
    simpa only [initialRestoreSetup,linear,List.append_nil,link,resetPointers] using h
  dsimp only
  rw [show 12*s.nr 2+41 = 6+(addressTime+(dt+1)) by dsimp [addressTime,dt]; omega,executes]
  exact ⟨congrArg (initialRestorePointers.length+·) pos,alive,slot,bits,offset,step,target,source,cells,
    memory,realBank,metadataPreserved,next⟩

private theorem initialRestoreBody_correct (s : ArithmeticState) (origin : ℕ → ℕ)
    (pc : s.pc = 0) (live : s.halted = false) (space : 3 ≤ 2^s.nr 2)
    (backup : ∀ i < 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0)+1,
      s.nm (initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) i) =
        origin (initialReportCell (s.nr 2) (s.nr 56) 1 i))
    (outside : ∀ j, (∀ i < 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0)+1,
          j ≠ childDataCell i) →
      s.nm (contextAddress (s.nr 2) 1 (s.nr 56+j)) = origin (contextAddress (s.nr 2) 1 (s.nr 56+j))) :
    let bits := s.nr 2
    let floor := s.nr 56
    let count := 3*s.nm (initialReportCell bits floor (2^bits-1) 0)+1
    let ticks := 12*bits+45+7*count
    let t := (arithmeticStep initialRestoreBody)^[ticks] s
    t.pc = initialRestoreBody.length ∧ t.halted = false ∧ t.nr 1 = 1 ∧
      t.nr 2 = bits ∧ t.nr 56 = floor ∧ t.nr 63 = 2 ∧ t.rm = s.rm ∧
      t.nr 57 = s.nr 57 ∧ t.nr 59 = s.nr 59 ∧
      contextBankView t.nm floor bits 1 = contextBankView origin floor bits 1 ∧
      (∀ a, (∀ i < count, a ≠ initialReportCell bits floor 1 i) → t.nm a = s.nm a) := by
  let a := 12*s.nr 2+41
  let scratch := 2^s.nr 2-1
  let count := 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) scratch 0)+1
  let q := (arithmeticStep initialRestoreSetup)^[a] s
  let u : ArithmeticState := {q with pc := 0}
  let k := 7*count+3
  let t := (arithmeticStep schedulerInitialCopyFields)^[k] u
  let done : List ArithmeticInstruction := [.natConst 63 2]
  obtain ⟨pos,alive,slot,width,floor,stride,target,source,items,mem,real,metadataPreserved,next⟩ :=
    initialRestoreSetup_correct s pc live space
  have scratchFits : scratch < 2^u.nr 2 := by change scratch < 2^q.nr 2; rw [width]; dsimp [scratch]; omega
  have rootFits : 1 < 2^u.nr 2 := by change 1 < 2^q.nr 2; rw [width]; omega
  have distinct : scratch ≠ 1 := by dsimp [scratch]; omega
  have src : u.nr 28 = initialReportCell (u.nr 2) (u.nr 56) scratch 0 := by
    simpa only [show u.nr 2 = s.nr 2 from width,show u.nr 56 = s.nr 56 from floor] using source
  have dst : u.nr 25 = initialReportCell (u.nr 2) (u.nr 56) 1 0 := by
    simpa only [show u.nr 2 = s.nr 2 from width,show u.nr 56 = s.nr 56 from floor] using target
  have step : u.nr 12 = 2*2^u.nr 2 := by simpa only [show u.nr 2 = s.nr 2 from width] using stride
  have size : u.nr 30 = count := items
  have uWidth : u.nr 2 = s.nr 2 := width
  have uFloor : u.nr 56 = s.nr 56 := floor
  have uMemory : u.nm = s.nm := mem
  have copied := initialRestoreImported_schedulerInitialCopy_report u scratch 1 rfl alive scratchFits rootFits distinct src dst step
  have restored := initialRestoreImported_schedulerInitialCopy_root_restored u origin scratch rfl alive scratchFits rootFits distinct
    src dst step (by simpa only [size,uWidth,uFloor,uMemory,count,scratch] using backup)
    (by simpa only [size,uWidth,uFloor,uMemory,count,scratch] using outside)
  dsimp only at copied restored
  rw [size,uWidth,uFloor] at copied restored
  obtain ⟨endPC,endLive,_,sameAt,keptReal,_,keep,_⟩ := copied
  change t.pc = schedulerInitialCopyFields.length at endPC
  change t.halted = false at endLive
  have copiedRun : (arithmeticStep initialRestoreBody)^[k+a] s = shiftPC initialRestoreSetup.length t :=
    initialRestoreImported_birthRunBlocks initialRestoreSetup schedulerInitialCopyFields done s a k alive pos endLive
  have tag : initialRestoreBody[initialRestoreSetup.length+schedulerInitialCopyFields.length]? = some (.natConst 63 2) := by
    simp [initialRestoreBody,List.append_assoc,List.getElem?_append_right]
  dsimp only
  rw [show 12*s.nr 2+45+7*count = (k+a)+1 by dsimp [k,a]; omega,Function.iterate_succ_apply',copiedRun]
  have tagStep : arithmeticStep initialRestoreBody (shiftPC initialRestoreSetup.length t) =
      {shiftPC initialRestoreSetup.length t with
        pc := initialRestoreSetup.length+schedulerInitialCopyFields.length+1
        nr := Function.update t.nr 63 2} := by
    have fetch : initialRestoreBody[(shiftPC initialRestoreSetup.length t).pc]? = some (.natConst 63 2) := by
      change initialRestoreBody[initialRestoreSetup.length+t.pc]? = _
      rwa [endPC]
    have running : (shiftPC initialRestoreSetup.length t).halted = false := endLive
    simp only [arithmeticStep,running,Bool.false_eq_true,if_false,fetch]
    simp [shiftPC,endPC]
  have slotAt : t.nr 1 = 1 := (keep 1 (by decide)).trans slot
  have widthAt : t.nr 2 = s.nr 2 := (keep 2 (by decide)).trans width
  have floorAt : t.nr 56 = s.nr 56 := (keep 56 (by decide)).trans floor
  have metadataAt : t.nr 57 = s.nr 57 := (keep 57 (by decide)).trans metadataPreserved
  have allocationAt : t.nr 59 = s.nr 59 := (keep 59 (by decide)).trans next
  have realAt : t.rm = s.rm := keptReal.trans real
  change contextBankView t.nm (s.nr 56) (s.nr 2) 1 =
    contextBankView origin (s.nr 56) (s.nr 2) 1 at restored
  rw [tagStep]
  simp [shiftPC,endLive,initialRestoreBody,Nat.add_assoc,slotAt,widthAt,floorAt,
    metadataAt,allocationAt,realAt,restored]
  intro addr untouched
  exact (sameAt addr (fun i hi => untouched i (by dsimp only [count,scratch] at hi; omega))).trans (congrFun mem addr)


private theorem schedulerInitialRestore_online (P pre post : OnlineProgram) (publish n m T : ℕ)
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
        origin (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+j))) :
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
      (∀ j ∈ ([38,41,58,61] : List ℕ), t.machine.nr j = s.machine.nr j) ∧ t.machine.rr 62 = s.machine.rr 62 := by
  let bits := s.machine.nr 2
  let floor := s.machine.nr 56
  let count := 3*s.machine.nm (initialReportCell bits floor (2^bits-1) 0)+1
  let k := 12*bits+45+7*count
  let u : InteractionState := {s with machine := {s.machine with pc := 0}}
  let t := (arithmeticStep initialRestoreBody)^[k] u.machine
  let q := {s with machine := shiftPC pre.length t,work := s.work+k}
  let run := onlineStep P n m 0 T ε G false S ω
  obtain ⟨pos,alive,slot,width,offset,flag,real,metadataPreserved,next,restored,frame⟩ :=
    initialRestoreBody_correct u.machine origin rfl live space backup outside
  have assembled : P = embedCoreBlock pre initialRestoreBody (.core (.jump publish)::post) := by
    simpa [schedulerInitialRestoreCode,embedCoreBlock,List.map_append,List.map_map,Function.comp_def,List.append_assoc] using layout
  have beforeJump : run^[k] s = q := by
    have switched := initialRestoreImported_embedCoreBlock_liveRun pre initialRestoreBody (.core (.jump publish)::post) n m 0 T ε G false S ω
      u k running alive
    have atStart : {u with machine := shiftPC pre.length u.machine} = s := by
      change {s with machine := {s.machine with pc := pre.length+0}} = s
      rw [Nat.add_zero,← pc]
    rw [← assembled,atStart] at switched
    exact switched
  have fetch : P[q.machine.pc]? = some (.core (.jump publish)) := by
    rw [show q.machine.pc = pre.length+initialRestoreBody.length from congrArg (pre.length+·) pos,assembled]
    simp [embedCoreBlock,List.append_assoc,List.getElem?_append_right]
  have core : (onlineCoreCode P)[q.machine.pc]? = some (.jump publish) := by
    rw [onlineCoreCode,List.getElem?_map,fetch]; rfl
  have step : run q = {q with machine := {q.machine with pc := publish},work := q.work+1} := by
    rw [show run q = _ from initialRestoreImported_onlineStep_core_fetch P n m 0 T ε G false S ω q (.jump publish) running alive fetch]
    have qLive : q.machine.halted = false := alive
    simp [arithmeticStep,qLive,core]
  have settled (j : ℕ) («protected» : j ∈ ([38,41,58,61,62] : List ℕ)) :
      t.nr j = s.machine.nr j ∧ t.rr j = s.machine.rr j := by
    have checked : ([38,41,58,61,62] : List ℕ).all (fun r => initialRestoreBody.all
        (fun op => decide (naturalDestination op ≠ some r ∧ realDestination op ≠ some r))) = true := by decide
    have wordSafe := List.all_eq_true.mp checked j «protected»
    have stable (op : ArithmeticInstruction) (member : op ∈ initialRestoreBody) :=
      of_decide_eq_true (List.all_eq_true.mp wordSafe op member)
    exact initialRestoreImported_arithmeticRun_preserves_register k (fun op member => (stable op member).1)
      (fun op member => (stable op member).2)
  dsimp only
  have directStep : onlineStep P n m 0 T ε G false S ω q =
      {q with machine := {q.machine with pc := publish},work := q.work+1} := step
  rw [show 12*bits+46+7*count = k+1 by dsimp [k]; omega,Function.iterate_succ_apply',beforeJump,directStep]
  refine ⟨by simp [q,k,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],rfl,alive,slot,width,offset,flag,
    real,metadataPreserved,next,restored,frame,?_,(settled 62 (by decide)).2⟩
  intro j «protected»
  exact (settled j (by simp only [List.mem_cons,List.mem_singleton] at «protected» ⊢; tauto)).1

private theorem schedulerInitialGate_online (P pre post : OnlineProgram)
    (cutoff first later n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ [.core (.natConst 8 cutoff),.core (.natBranch 63 8 first later)] ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let q := {s.machine with
      pc := if s.machine.nr 63 ≤ cutoff then first else later
      nr := Function.update s.machine.nr 8 cutoff}
    (onlineStep P n m 0 T ε G false S ω)^[2] s = {s with machine := q,work := s.work+2} := by
  let gate : List ArithmeticInstruction := [.natConst 8 cutoff,.natBranch 63 8 first later]
  let code := List.replicate pre.length ArithmeticInstruction.halt ++ gate
  have atFirst : code[pre.length]? = some (.natConst 8 cutoff) := by
    simp [code,gate,List.getElem?_append_right]
  have atSecond : code[pre.length+1]? = some (.natBranch 63 8 first later) := by
    simp [code,gate,List.getElem?_append_right,Nat.add_sub_cancel_left]
  have step : (arithmeticStep code)^[2] s.machine =
      {s.machine with
        pc := if s.machine.nr 63 ≤ cutoff then first else later
        nr := Function.update s.machine.nr 8 cutoff} := by
    simp [arithmeticStep,Function.iterate_succ_apply',pc,live,atFirst,atSecond]
  have survives : ((arithmeticStep code)^[2] s.machine).halted = false := by rw [step]; exact live
  have online := initialRestoreImported_schedulerAbsoluteCore_run pre post gate n m T ε G S ω s 2 running survives
  simpa only [gate,List.map_cons,List.map_nil,← layout,code,step] using online

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialOutputFinish from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  (∀ (P pre post : OnlineProgram) (replay n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialOutputFinish replay).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let r := Function.update (Function.update (Function.update (Function.update (Function.update s.machine.nr
      28 (s.machine.nr 54+s.machine.nr 12)) 8 0) 60 (s.machine.nr 62)) 63 1) 1 1
    let q := {s.machine with pc := replay,nr := r,nm := Function.update s.machine.nm (s.machine.nr 54) (s.machine.nr 62)}
    (onlineStep P n m 0 T ε G false S ω)^[7] s = {s with machine := q,work := s.work+7}) ∧
  (∀ (P pre post : OnlineProgram) (publish n m T : ℕ)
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
      (∀ j ∈ ([38,41,58,61] : List ℕ), t.machine.nr j = s.machine.nr j) ∧ t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (P pre post : OnlineProgram)
    (cutoff first later n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ [.core (.natConst 8 cutoff),.core (.natBranch 63 8 first later)] ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let q := {s.machine with
      pc := if s.machine.nr 63 ≤ cutoff then first else later
      nr := Function.update s.machine.nr 8 cutoff}
    (onlineStep P n m 0 T ε G false S ω)^[2] s = {s with machine := q,work := s.work+2}) :=
  ⟨@initialOutputFinish_online, @schedulerInitialRestore_online, @schedulerInitialGate_online⟩

#print axioms solution
