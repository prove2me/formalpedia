-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_storage_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:42:43.047173+00:00
-- url     : https://prove2.me/submissions/c97071f4-dfcf-4aaa-a810-b44b78502948

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing


namespace AdaptiveRefresh.Main.Reduction

private theorem initialStorage_coreFetch
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)) :
    onlineStep P n m b T ε G d S ω s =
      {s with machine := arithmeticStep (onlineCoreCode P) s.machine, work := s.work+1} :=
  child_compiler_specifications.2.2.2.2.2.2 P n m b T ε G d S ω s op hd hh hf

open private initialDirectory from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectoryWrite initialDirectoryValue from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialErase from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRemoval from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialEraseFlag from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

private theorem initialStorageImported_arithmeticRun_preserves_register : (∀ {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r),
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r) :=
  scheduler_birth_install_specifications.1

private theorem initialStorageImported_birthRunBlocks : (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) :=
  scheduler_birth_install_specifications.2.1

private theorem initialStorageImported_contextMemoryCode_correct : (∀ (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm)) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.1

private theorem initialStorageImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem administrative_work {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}) :
    t = {s with machine := t.machine,work := s.work+(b+a)} := by
  calc
    t = {u with machine := t.machine,work := u.work+b} := second
    _ = _ := by rw [first]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem initialDirectory_correct (store : Bool) (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) :
    let addr := contextAddress (s.nr 2) (s.nr 52) (s.nr 56+s.nr 27)
    let t := (arithmeticStep (initialDirectory store))^[4*s.nr 2+12] s
    t.pc = (initialDirectory store).length ∧ t.halted = false ∧
      t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 48 = s.nr 1 ∧ t.nr 8 = 0 ∧
      t.nr 7 = (if store then s.nr 7 else s.nm addr) ∧
      t.nm = (if store then Function.update s.nm addr (s.nr 7) else s.nm) ∧ t.rm = s.rm ∧
      (∀ j, 9 ≤ j → j ≠ 48 → t.nr j = s.nr j) := by
  let setup : List ArithmeticInstruction := [.natConst 8 0,.natAdd 48 1 8,.natAdd 1 52 8,.natAdd 0 56 27]
  let access := contextMemoryCode false store
  let tail : List ArithmeticInstruction := [.natAdd 1 48 8]
  let addr := contextAddress (s.nr 2) (s.nr 52) (s.nr 56+s.nr 27)
  let registers := Function.update (Function.update (Function.update (Function.update s.nr 8 0)
    48 (s.nr 1)) 1 (s.nr 52)) 0 (s.nr 56+s.nr 27)
  let u : ArithmeticState := {s with pc := 0,nr := registers}
  have start : (arithmeticStep setup)^[4] s = shiftPC setup.length u := by
    simp [setup,u,registers,shiftPC,arithmeticStep,Function.iterate_succ_apply',pc,live]
  let k := 4*s.nr 2+7
  let q := (arithmeticStep access)^[k] u
  have operation : q.pc = 10 ∧ q.halted = false ∧
      q.nr 7 = (if store then s.nr 7 else s.nm addr) ∧
      q.nm = (if store then Function.update s.nm addr (s.nr 7) else s.nm) ∧ q.rm = s.rm := by
    have h := initialStorageImported_contextMemoryCode_correct false store u rfl live
    rw [show u.nr 2 = s.nr 2 from rfl] at h
    have facts := And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.2.1 h.2.2.2.2.2)))
    cases store <;> exact facts
  obtain ⟨endAccess,alive,value,mem,real⟩ := operation
  have control (j : ℕ) (safe : j = 2 ∨ 8 ≤ j) : q.nr j = u.nr j := by
    apply (initialStorageImported_arithmeticRun_preserves_register (p := access) (s := u) (r := j) k ?_ ?_).1
    · cases store <;> simp [access,contextMemoryCode,contextAddressCode,contextAccess,naturalDestination] <;> omega
    · cases store <;> simp [access,contextMemoryCode,contextAddressCode,contextAccess,realDestination]
  have startPc : ((arithmeticStep setup)^[4] s).pc = setup.length := by simp [start,shiftPC,u]
  have startLive : ((arithmeticStep setup)^[4] s).halted = false := by simp [start,shiftPC,u,live]
  have reset : {(arithmeticStep setup)^[4] s with pc := 0} = u := by rw [start] <;> rfl
  have linked := initialStorageImported_birthRunBlocks setup access tail s 4 k startLive startPc (by rw [reset]; exact alive)
  have run : (arithmeticStep (initialDirectory store))^[k+4] s = shiftPC 4 q := by
    dsimp only at linked
    rw [reset] at linked
    exact linked
  have restore : (initialDirectory store)[14]? = some (.natAdd 1 48 8) := by cases store <;> rfl
  have kept (j : ℕ) (high : 9 ≤ j) (safe : j ≠ 48) : q.nr j = s.nr j := by
    rw [control j (Or.inr (by omega))]
    simp [u,registers,safe,Function.update_of_ne (show j ≠ 0 by omega),
      Function.update_of_ne (show j ≠ 1 by omega),Function.update_of_ne (show j ≠ 8 by omega)]
  dsimp only
  rw [show 4*s.nr 2+12 = (k+4)+1 from rfl,Function.iterate_succ_apply',run]
  simp only [arithmeticStep,shiftPC,endAccess,alive,restore,Bool.false_eq_true,if_false]
  cases store <;>
    simp [value,mem,real,control 48 (by decide),control 8 (by decide),control 2 (by decide),
      u,registers,addr,Nat.add_zero,initialDirectory,contextMemoryCode,contextAddressCode]
  all_goals intro j above safe; simpa [Function.update_of_ne (show j ≠ 1 by omega)] using kept j above safe

private theorem initialDirectory_online (P pre post : OnlineProgram) (store : Bool) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre (initialDirectory store) post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let ticks := 4*s.machine.nr 2+12
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+(initialDirectory store).length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      t.machine.nr 48 = s.machine.nr 1 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nr 7 = (if store then s.machine.nr 7 else s.machine.nm address) ∧
      t.machine.nm = (if store then Function.update s.machine.nm address (s.machine.nr 7) else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧
      (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j) := by
  let u : InteractionState := {s with machine := {s.machine with pc := 0}}
  let ticks := 4*s.machine.nr 2+12
  obtain ⟨pos,alive,root,width,rootCopy,zero,value,mem,real,control⟩ := initialDirectory_correct store u.machine rfl live
  have placed := initialStorageImported_embedCoreBlock_liveRun pre (initialDirectory store) post n m 0 T ε G false S ω u ticks running alive
  have start : ({u with machine := shiftPC pre.length u.machine} : InteractionState) = s := by
    simpa [u,shiftPC,← pc]
  rw [← layout,start] at placed
  dsimp only
  rw [placed]
  exact ⟨rfl,congrArg (pre.length+·) pos,alive,root,width,rootCopy,zero,value,mem,real,control⟩

private theorem initialDirectoryWrite_online (P pre post : OnlineProgram) (create : Bool)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialDirectoryWrite pre.length create).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let ticks := (initialDirectoryValue create).length+4*s.machine.nr 2+12
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+(initialDirectoryWrite pre.length create).length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nm = Function.update s.machine.nm address (if create then s.machine.nr 53 else 0) ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j) := by
  let setup := initialDirectoryValue create
  let u : InteractionState := {s with machine := {s.machine with pc := 0}}
  let q := (arithmeticStep setup)^[setup.length] u.machine
  let ready := {s with machine := shiftPC pre.length q,work := s.work+setup.length}
  let front := embedCoreBlock pre setup []
  let run := onlineStep P n m 0 T ε G false S ω
  have frontLength : front.length = pre.length+setup.length := by simp [front,embedCoreBlock]
  have changes : q.pc = setup.length ∧ q.halted = false ∧
      q.nr 7 = (if create then s.machine.nr 53 else 0) ∧
      q.nm = s.machine.nm ∧ q.rm = s.machine.rm ∧
      (∀ j, j ≠ 7 → j ≠ 8 → q.nr j = s.machine.nr j) := by
    cases create <;>
      simp [q,u,setup,initialDirectoryValue,Function.iterate_succ_apply',arithmeticStep,live] <;>
      intro j h7 h8 <;> simp only [Function.update_of_ne h7,Function.update_of_ne h8]
  obtain ⟨next,alive,value,nat,real,kept⟩ := changes
  have linear : setup.map (relocateBranch pre.length) = setup := by cases create <;> rfl
  have setupRelocated : setup.map (fun ins => OnlineInstruction.core (relocateBranch pre.length ins)) = setup.map .core := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map OnlineInstruction.core) linear
  have placed : P = embedCoreBlock front (initialDirectory true) post := by
    rw [layout]
    change pre++(setup++(initialDirectory true).map (relocateBranch (pre.length+setup.length))).map .core++post = _
    simp only [front,embedCoreBlock,List.append_nil,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
    rw [setupRelocated]
    simp only [List.length_append,List.length_map,frontLength]
  have prep : run^[setup.length] s = ready := by
    have first := initialStorageImported_embedCoreBlock_liveRun pre setup ((initialDirectory true).map
      (fun ins => .core (relocateBranch front.length ins))++post) n m 0 T ε G false S ω u setup.length running alive
    have start : ({u with machine := shiftPC pre.length u.machine} : InteractionState) = s := by
      simpa [u,shiftPC,← pc]
    have same : embedCoreBlock pre setup ((initialDirectory true).map
        (fun ins => .core (relocateBranch front.length ins))++post) = P := by
      rw [placed]
      simp [front,embedCoreBlock,List.append_assoc]
    rw [same,start] at first
    exact first
  obtain ⟨status,endPC,stable,slot,width,_,zero,_,mem,rb,control⟩ :=
    initialDirectory_online P front post true n m T ε G S ω ready placed
      (by simp [ready,shiftPC,frontLength,next]) alive running
  dsimp only
  rw [show setup.length+4*s.machine.nr 2+12 = (4*ready.machine.nr 2+12)+setup.length by
    simp [ready,shiftPC,kept 2 (by decide) (by decide)]; omega,Function.iterate_add_apply,prep]
  refine ⟨?_,?_,stable,slot.trans (kept 1 (by decide) (by decide)),
    width.trans (kept 2 (by decide) (by decide)),zero,?_,rb.trans real,?_⟩
  · simpa [ready,shiftPC,kept 2 (by decide) (by decide),Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using status
  · simpa [initialDirectoryWrite,setup,frontLength,Nat.add_assoc] using endPC
  · simpa only [show ready.machine.nm = s.machine.nm from nat,show ready.machine.nr 7 = _ from value,
      show ready.machine.nr 2 = _ from kept 2 (by decide) (by decide),
      show ready.machine.nr 27 = _ from kept 27 (by decide) (by decide),
      show ready.machine.nr 52 = _ from kept 52 (by decide) (by decide),
      show ready.machine.nr 56 = _ from kept 56 (by decide) (by decide),if_true] using mem
  · intro j high distinct
    exact (control j high distinct).trans (kept j (by omega) (by omega))

private theorem initialEraseFlag_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0) (root : s.nr 48 = s.nr 1) :
    let address := contextAddress (s.nr 2) (s.nr 7) (s.nr 56+s.nr 15)
    let t := (arithmeticStep initialEraseFlag)^[4*s.nr 2+11] s
    t.pc = initialEraseFlag.length ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧
      t.nm = Function.update s.nm address 1 ∧ t.rm = s.rm ∧
      (∀ j, 8 ≤ j → t.nr j = s.nr j) := by
  let select : List ArithmeticInstruction := [.natAdd 1 7 8,.natAdd 0 56 15,.natConst 7 1]
  let access := contextMemoryCode false true
  let restore : List ArithmeticInstruction := [.natAdd 1 48 8]
  let registers := Function.update (Function.update (Function.update s.nr 1 (s.nr 7)) 0 (s.nr 56+s.nr 15)) 7 1
  let u : ArithmeticState := {s with pc := 0,nr := registers}
  let k := 4*s.nr 2+7
  let q := (arithmeticStep access)^[k] u
  have start : (arithmeticStep select)^[3] s = shiftPC 3 u := by
    simp [select,u,registers,shiftPC,arithmeticStep,Function.iterate_succ_apply',pc,live,zero]
  obtain ⟨pos,alive,_,_,mem,real⟩ := initialStorageImported_contextMemoryCode_correct false true u rfl live
  simp only [show u.nr 2 = s.nr 2 from rfl] at pos alive mem real
  have keep (j : ℕ) (safe : j = 2 ∨ 8 ≤ j) : q.nr j = s.nr j := by
    have keepAccess := initialStorageImported_arithmeticRun_preserves_register (p := access) (s := u) (r := j) k
      (by simp [access,contextMemoryCode,contextAddressCode,contextAccess,naturalDestination] <;> omega)
      (by simp [access,contextMemoryCode,contextAddressCode,contextAccess,realDestination])
    exact keepAccess.1.trans (by simp [u,registers,Function.update_of_ne (show j ≠ 7 by omega),
      Function.update_of_ne (show j ≠ 0 by omega),Function.update_of_ne (show j ≠ 1 by omega)])
  have linked : (arithmeticStep initialEraseFlag)^[k+3] s = shiftPC 3 q := by
    have reset : {(arithmeticStep select)^[3] s with pc := 0} = u := by rw [start] <;> rfl
    have run := initialStorageImported_birthRunBlocks select access restore s 3 k
      (by rw [start]; exact live) (by rw [start]; rfl) (by rw [reset]; exact alive)
    dsimp only at run
    rw [reset] at run
    exact run
  have endWord : initialEraseFlag[13]? = some (.natAdd 1 48 8) := rfl
  have stored : q.nm = Function.update s.nm (contextAddress (s.nr 2) (s.nr 7) (s.nr 56+s.nr 15)) 1 := by
    exact mem
  dsimp only
  rw [show 4*s.nr 2+11 = (k+3)+1 from rfl,Function.iterate_succ_apply',linked]
  simp only [arithmeticStep,shiftPC,endWord,show q.pc = 10 from pos,show q.halted = false from alive,
    Bool.false_eq_true,if_false]
  simp [keep 48 (by decide),keep 8 (by decide),keep 2 (by decide),root,zero,stored,show q.rm = s.rm from real,
    initialEraseFlag,contextMemoryCode,contextAddressCode]
  intro j safe
  simpa [Function.update_of_ne (show j ≠ 1 by omega)] using keep j (Or.inr safe)

private theorem initialEraseFlag_online (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialEraseFlag post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 8 = 0) (root : s.machine.nr 48 = s.machine.nr 1) :
    let ticks := 4*s.machine.nr 2+11
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 7) (s.machine.nr 56+s.machine.nr 15)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+initialEraseFlag.length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      t.machine.nm = Function.update s.machine.nm address 1 ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 8 ≤ j → t.machine.nr j = s.machine.nr j) := by
  let u : InteractionState := {s with machine := {s.machine with pc := 0}}
  obtain ⟨pos,alive,slot,width,mem,real,control⟩ := initialEraseFlag_correct u.machine rfl live zero root
  have placed := initialStorageImported_embedCoreBlock_liveRun pre initialEraseFlag post n m 0 T ε G false S ω
    u (4*s.machine.nr 2+11) running alive
  rw [← layout,show ({u with machine := shiftPC pre.length u.machine} : InteractionState) = s by simpa [u,shiftPC,← pc]]
    at placed
  dsimp only
  rw [placed]
  exact ⟨rfl,congrArg (pre.length+·) pos,alive,slot,width,mem,real,control⟩

private theorem initialErase_online (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialErase pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let slot := s.machine.nm (contextAddress bits (s.machine.nr 52) (floor+s.machine.nr 27))
    let mark := contextAddress bits slot (floor+s.machine.nr 15)
    let ticks := 8*bits+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = bits ∧
      t.machine.nm = Function.update s.machine.nm mark 1 ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j) := by
  let lookup := embedCoreBlock pre (initialDirectory false) []
  let flag := embedCoreBlock lookup initialEraseFlag []
  let rest := .core (.jump again)::post
  let run := onlineStep P n m 0 T ε G false S ω
  let k := 4*s.machine.nr 2+12
  let l := 4*s.machine.nr 2+11
  let q := run^[k] s
  let t := run^[l] q
  have lookupLen : lookup.length = pre.length+(initialDirectory false).length := by simp [lookup,embedCoreBlock]
  have flagLen : flag.length = lookup.length+initialEraseFlag.length := by simp [flag,embedCoreBlock]
  have directoryLayout : P = embedCoreBlock pre (initialDirectory false) (initialEraseFlag.map
      (fun ins => .core (relocateBranch lookup.length ins)) ++ rest) := by
    simpa [initialErase,lookupLen,embedCoreBlock,rest,List.map_append,List.map_map,Function.comp_def,List.append_assoc] using layout
  have flagLayout : P = embedCoreBlock lookup initialEraseFlag rest := by
    simpa [lookup,embedCoreBlock,List.append_assoc] using directoryLayout
  obtain ⟨status,qPc,qLive,root,qBits,rootSaved,zero,value,mem,real,control⟩ :=
    initialDirectory_online P pre _ false n m T ε G S ω s directoryLayout pc live running
  have qRunning : q.done = false := (congrArg InteractionState.done status).trans running
  have committed := initialEraseFlag_online P lookup rest n m T ε G S ω q flagLayout
    (qPc.trans lookupLen.symm) qLive qRunning zero (rootSaved.trans root.symm)
  dsimp only at committed
  rw [qBits] at committed
  obtain ⟨flagStatus,tPc,tLive,tRoot,tBits,tMem,tReal,tControl⟩ := committed
  have tRunning : t.done = false := (congrArg InteractionState.done flagStatus).trans qRunning
  have fetch : P[t.machine.pc]? = some (.core (.jump again)) := by
    rw [show t.machine.pc = flag.length from tPc.trans flagLen.symm]
    have flat : embedCoreBlock lookup initialEraseFlag rest = flag++rest := by
      simp only [flag,embedCoreBlock,List.append_assoc,List.append_nil]
    rw [flagLayout,flat]
    simp [rest]
  have jump : run t = {t with machine := {t.machine with pc := again},work := t.work+1} := by
    have alive : t.machine.halted = false := tLive
    simpa [arithmeticStep,onlineCoreCode,fetch,alive] using
      initialStorage_coreFetch P n m 0 T ε G false S ω t (.jump again) tRunning tLive fetch
  dsimp only
  change let u := run^[8*s.machine.nr 2+24] s; _
  rw [show 8*s.machine.nr 2+24 = (l+k)+1 by dsimp [l,k]; omega,Function.iterate_succ_apply',
    Function.iterate_add_apply,jump]
  refine ⟨?_,rfl,tLive,tRoot.trans root,tBits,?_,tReal.trans real,?_⟩
  · have combined : t = {s with machine := t.machine, work := s.work+(l+k)} :=
      administrative_work status flagStatus
    have done := congrArg (fun z : InteractionState => {z with machine := {z.machine with pc := again}, work := z.work+1}) combined
    exact done
  · change t.machine.nm = _
    have read : q.machine.nr 7 = s.machine.nm (contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)) := value
    have same : q.machine.nm = s.machine.nm := mem
    have base : q.machine.nr 56 = s.machine.nr 56 := control 56 (by decide) (by decide)
    have edge : q.machine.nr 15 = s.machine.nr 15 := control 15 (by decide) (by decide)
    change t.machine.nm = Function.update q.machine.nm (contextAddress (s.machine.nr 2) (q.machine.nr 7)
      (q.machine.nr 56+q.machine.nr 15)) 1 at tMem
    rw [same,read,base,edge] at tMem
    exact tMem
  · intro j high safe
    exact (tControl j (by omega)).trans (control j high safe)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialDirectory from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectoryWrite initialDirectoryValue from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialErase from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  (∀ (P pre post : OnlineProgram) (store : Bool) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre (initialDirectory store) post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+12
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+(initialDirectory store).length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      t.machine.nr 48 = s.machine.nr 1 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nr 7 = (if store then s.machine.nr 7 else s.machine.nm address) ∧
      t.machine.nm = (if store then Function.update s.machine.nm address (s.machine.nr 7) else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧
      (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (create : Bool)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialDirectoryWrite pre.length create).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let ticks := (initialDirectoryValue create).length+4*s.machine.nr 2+12
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+(initialDirectoryWrite pre.length create).length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nm = Function.update s.machine.nm address (if create then s.machine.nr 53 else 0) ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialErase pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let slot := s.machine.nm (contextAddress bits (s.machine.nr 52) (floor+s.machine.nr 27))
    let mark := contextAddress bits slot (floor+s.machine.nr 15)
    let ticks := 8*bits+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = bits ∧
      t.machine.nm = Function.update s.machine.nm mark 1 ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) :=
  ⟨@initialDirectory_online, @initialDirectoryWrite_online, @initialErase_online⟩

#print axioms solution
