-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_emit_birth_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T12:36:09.354534+00:00
-- url     : https://prove2.me/submissions/745641db-fb4d-45ea-abfd-6d17608b5fb0

import Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
import Theorems.hex_6b.hex_dd.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_birth_packet_specifications
import Theorems.hex_f3.hex_c1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_storage_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private writeInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private emitInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectory from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialEmitBranch from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private writeInitialBirthData from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem initialBirthImported_writeInitialBirthData_relocate : (∀ (base : ℕ),
    (writeInitialBirthData 0).map (relocateBranch base) = writeInitialBirthData base) :=
  scheduler_initial_birth_packet_specifications.2.1

private theorem initialBirthImported_writeInitialBirthData_correct : (∀ (s : ArithmeticState) (labels edges : Graph) (good : Edge → Bool)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 8 = 0) (positive : 0 < s.nr 12)
    (parents : s.nr 10 = labels.length) (nrEdges : s.nr 11 = edges.length)
    (data : ∀ i e, (labels++edges)[i]? = some e →
      initialReadEdge s.nm (s.nr 28+s.nr 12*(3*i)) (s.nr 12) = e)
    (flags : ∀ e ∈ edges, good e = true ↔ s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id)) = 0)
    (apart : ∀ i j, s.nr 28+s.nr 12*i ≠ s.nr 30+s.nr 12*j)
    (flagApart : ∀ e ∈ edges, ∀ i, contextAddress (s.nr 2) (s.nr 46) (s.nr 56+e.id) ≠ s.nr 30+s.nr 12*i),
    let packet := initialBirthPacket (s.nr 27) labels (edges.filter good)
    ∃ ticks ≤ (4*s.nr 2+35)*(2+labels.length+edges.length),
      let t := (arithmeticStep (writeInitialBirthData 0))^[ticks] s
      t.pc = (writeInitialBirthData 0).length ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*(3*(labels.length+edges.length)) ∧
      t.nr 30 = s.nr 30+s.nr 12*(3*packet.length) ∧ t.nr 62 = s.nr 62+packet.length ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ i e, packet[i]? = some e → initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e) ∧
      (∀ address, (∀ i < 3*packet.length, address ≠ s.nr 30+s.nr 12*i) → t.nm address = s.nm address) ∧
      t.nr 1 = s.nr 1 ∧ t.nr 9 = 1 ∧
      (∀ j ∈ ([2,12,51,52,53,54,55,56,59,60] : List ℕ), t.nr j = s.nr j)) :=
  scheduler_initial_birth_packet_specifications.2.2

private theorem initialBirthImported_initialDirectory_online : (∀ (P pre post : OnlineProgram) (store : Bool) (n m T : ℕ)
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
      (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_initial_storage_specifications.1

private theorem initialBirthImported_schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem initialBirthImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem initialBirthImported_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem initialEmitBranch_online (P pre post : OnlineProgram) (birth skip n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialEmitBranch pre.length birth skip).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 8 = 0) (one : s.machine.nr 9 = 1) :
    let stamp := s.machine.nr 53
    let desired := s.machine.nr 7
    let ticks := if stamp ≤ desired then 4 else 3
    let q := {s.machine with
      pc := if stamp = desired then birth else skip
      nr := Function.update (Function.update s.machine.nr 46 stamp) 53 (stamp-1)}
    (onlineStep P n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q,work := s.work+ticks} := by
  let block := initialEmitBranch pre.length birth skip
  let code := List.replicate pre.length ArithmeticInstruction.halt ++ block
  let stamp := s.machine.nr 53
  let desired := s.machine.nr 7
  let ticks := if stamp ≤ desired then 4 else 3
  let q := {s.machine with
    pc := if stamp = desired then birth else skip
    nr := Function.update (Function.update s.machine.nr 46 stamp) 53 (stamp-1)}
  have fetch (j : ℕ) (within : j < block.length) : code[pre.length+j]? = block[j]? := by
    have bound : (List.replicate pre.length ArithmeticInstruction.halt).length ≤ pre.length+j := by simp
    simp only [code,List.getElem?_append_right bound,List.length_replicate,Nat.add_sub_cancel_left]
  have len : block.length = 4 := rfl
  have a : code[pre.length]? = some (.natAdd 46 53 8) := by simpa [block,initialEmitBranch] using fetch 0 (by omega)
  have b : code[pre.length+1]? = some (.natSub 53 53 9) := fetch 1 (by omega)
  have c : code[pre.length+2]? = some (.natBranch 46 7 (pre.length+3) skip) := fetch 2 (by omega)
  have d : code[pre.length+3]? = some (.natBranch 7 46 birth skip) := fetch 3 (by omega)
  have execute : (arithmeticStep code)^[ticks] s.machine = q := by
    by_cases after : stamp ≤ desired
    · by_cases same : stamp = desired
      · have before : desired ≤ stamp := by omega
        simp [ticks,q,arithmeticStep,Function.iterate_succ_apply',pc,live,zero,one,a,b,c,d,
          stamp,desired,after,before,same]
      · have before : ¬desired ≤ stamp := by omega
        simp [ticks,q,arithmeticStep,Function.iterate_succ_apply',pc,live,zero,one,a,b,c,d,
          stamp,desired,after,before,same]
    · have same : stamp ≠ desired := by omega
      simp [ticks,q,arithmeticStep,Function.iterate_succ_apply',pc,live,zero,one,a,b,c,
        stamp,desired,after,same]
  have still : ((arithmeticStep code)^[ticks] s.machine).halted = false := by rw [execute]; exact live
  have online := initialBirthImported_schedulerAbsoluteCore_run pre post block n m T ε G S ω s ticks running still
  simpa only [← layout,block,code,execute] using online

private theorem writeInitialBirth_online (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (labels edges : Graph) (good : Edge → Bool)
    (layout : P = pre++(writeInitialBirth pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 8 = 0) (positive : 0 < s.machine.nr 12)
    (parents : s.machine.nr 10 = labels.length) (nrEdges : s.machine.nr 11 = edges.length)
    (data : ∀ i e, (labels++edges)[i]? = some e →
      initialReadEdge s.machine.nm (s.machine.nr 28+s.machine.nr 12*(3*i)) (s.machine.nr 12) = e)
    (flags : ∀ e ∈ edges, good e = true ↔ s.machine.nm
      (contextAddress (s.machine.nr 2) (s.machine.nr 46) (s.machine.nr 56+e.id)) = 0)
    (apart : ∀ i j, s.machine.nr 28+s.machine.nr 12*i ≠ s.machine.nr 30+s.machine.nr 12*j)
    (flagApart : ∀ e ∈ edges, ∀ i, contextAddress (s.machine.nr 2) (s.machine.nr 46) (s.machine.nr 56+e.id) ≠
      s.machine.nr 30+s.machine.nr 12*i) :
    let packet := initialBirthPacket (s.machine.nr 27) labels (edges.filter good)
    ∃ ticks ≤ (4*s.machine.nr 2+35)*(2+labels.length+edges.length)+1,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 28 = s.machine.nr 28+s.machine.nr 12*(3*(labels.length+edges.length)) ∧
      t.machine.nr 30 = s.machine.nr 30+s.machine.nr 12*(3*packet.length) ∧
      t.machine.nr 62 = s.machine.nr 62+packet.length ∧ t.machine.rm = s.machine.rm ∧
      (∀ i e, packet[i]? = some e →
        initialReadEdge t.machine.nm (s.machine.nr 30+s.machine.nr 12*(3*i)) (s.machine.nr 12) = e) ∧
      (∀ address, (∀ i < 3*packet.length, address ≠ s.machine.nr 30+s.machine.nr 12*i) →
        t.machine.nm address = s.machine.nm address) ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 9 = 1 ∧
      (∀ j ∈ ([2,12,51,52,53,54,55,56,59,60] : List ℕ), t.machine.nr j = s.machine.nr j) := by
  let initial : InteractionState := {s with machine := {s.machine with pc := 0}}
  let run := onlineStep P n m 0 T ε G false S ω
  let body := writeInitialBirthData 0
  obtain ⟨ticks,cost,pos,alive,src,dst,tally,real,_,writes,untouched,slot,one,controls⟩ :=
    initialBirthImported_writeInitialBirthData_correct initial.machine labels edges good rfl live zero positive parents nrEdges data flags apart flagApart
  let q := {s with machine := shiftPC pre.length ((arithmeticStep body)^[ticks] initial.machine),work := s.work+ticks}
  have embedded : P = embedCoreBlock pre body (.core (.jump again)::post) := by
    have mapping : (writeInitialBirthData 0).map (fun ins => OnlineInstruction.core (relocateBranch pre.length ins)) =
        (writeInitialBirthData pre.length).map OnlineInstruction.core := by
      rw [← initialBirthImported_writeInitialBirthData_relocate,List.map_map]
      rfl
    rw [layout]
    simp only [body,writeInitialBirth,embedCoreBlock,List.map_append,List.map_cons,List.map_nil,
      mapping,List.append_assoc,List.singleton_append]
  have beforeJump : run^[ticks] s = q := by
    have h := initialBirthImported_embedCoreBlock_liveRun pre body (.core (.jump again)::post) n m 0 T ε G false S ω
      initial ticks running alive
    rw [← embedded,show ({initial with machine := shiftPC pre.length initial.machine} : InteractionState) = s by
      change {s with machine := {s.machine with pc := pre.length+0}} = s
      rw [Nat.add_zero,← pc]] at h
    exact h
  have jumpAt : P[q.machine.pc]? = some (.core (.jump again)) := by
    rw [show q.machine.pc = pre.length+body.length from congrArg (pre.length+·) pos,embedded]
    have length : (pre++(body.map (relocateBranch pre.length)).map OnlineInstruction.core).length =
        pre.length+body.length := by simp
    change ((pre++(body.map (relocateBranch pre.length)).map OnlineInstruction.core)++
      (.core (.jump again)::post))[pre.length+body.length]? = _
    rw [← length,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have core : (onlineCoreCode P)[q.machine.pc]? = some (.jump again) := by
    rw [onlineCoreCode,List.getElem?_map,jumpAt]; rfl
  have jump : run q = {q with machine := {q.machine with pc := again},work := q.work+1} := by
    rw [show run q = _ from initialBirthImported_onlineStep_core_fetch P n m 0 T ε G false S ω q (.jump again) running alive jumpAt]
    have qAlive : q.machine.halted = false := alive
    simp only [arithmeticStep,qAlive,Bool.false_eq_true,if_false,core]
  have costAt : ticks ≤ (4*s.machine.nr 2+35)*(2+labels.length+edges.length) := cost
  have completed : run^[ticks+1] s =
      {q with machine := {q.machine with pc := again},work := q.work+1} := by
    rw [Function.iterate_succ_apply',beforeJump,jump]
  refine ⟨ticks+1,by omega,?_⟩
  dsimp only
  have completedAt : (onlineStep P n m 0 T ε G false S ω)^[ticks+1] s =
      {q with machine := {q.machine with pc := again},work := q.work+1} := completed
  rw [completedAt]
  exact ⟨by simp [q,Nat.add_assoc],rfl,alive,src,dst,tally,real,writes,untouched,slot,one,controls⟩

private theorem initialEmitBirth_dispatch (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(emitInitialBirth pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1) :
    ∃ birthPre birthPost skipPre : OnlineProgram,
      P = birthPre++(writeInitialBirth birthPre.length again).map .core++birthPost ∧
      P = embedCoreBlock skipPre skipBirthPayloadCode (.core (.jump again)::post) ∧
      let stamp := s.machine.nr 53
      let desired := s.machine.nm (contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27))
      let ticks := 4*s.machine.nr 2+12+(if stamp ≤ desired then 4 else 3)
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = (if stamp = desired then birthPre.length else skipPre.length) ∧ t.machine.halted = false ∧
      t.machine.nr 46 = stamp ∧ t.machine.nr 53 = stamp-1 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 9 ≤ j) → j ≠ 46 → j ≠ 48 → j ≠ 53 → t.machine.nr j = s.machine.nr j) := by
  let directory := embedCoreBlock pre (initialDirectory false) []
  let birthAt := directory.length+4
  let write := (writeInitialBirth birthAt again).map OnlineInstruction.core
  let skipAt := birthAt+write.length
  let branch := (initialEmitBranch directory.length birthAt skipAt).map OnlineInstruction.core
  let birthPre := directory++branch
  let skipPre := birthPre++write
  let birthPost := (skipBirthPayloadCode.map (fun op => .core (relocateBranch skipAt op)))++(.core (.jump again)::post)
  have startBirth : birthPre.length = birthAt := by simp [birthPre,branch,birthAt,initialEmitBranch]
  have startSkip : skipPre.length = skipAt := by simp [skipPre,skipAt,startBirth]
  have program : P = directory++branch++write++birthPost := by
    simpa [directory,birthAt,write,skipAt,branch,birthPost,emitInitialBirth,embedCoreBlock,
      List.map_map,List.map_append,Function.comp_def,List.append_assoc] using layout
  have atDirectory : P = embedCoreBlock pre (initialDirectory false) (branch++write++birthPost) := by
    rw [program]
    simp only [directory,embedCoreBlock,List.append_nil,List.append_assoc]
  have atBranch : P = directory++branch++(write++birthPost) := by simpa only [List.append_assoc] using program
  refine ⟨birthPre,birthPost,skipPre,?_,?_,?_⟩
  · simpa only [birthPre,startBirth,write,List.append_assoc] using program
  · rw [embedCoreBlock,startSkip]
    simpa only [skipPre,birthPre,birthPost,List.append_assoc] using program
  let run := onlineStep P n m 0 T ε G false S ω
  let k := 4*s.machine.nr 2+12
  let q := run^[k] s
  obtain ⟨status,arrived,alive,slot,width,_,zero,value,nat,real,control⟩ :=
    initialBirthImported_initialDirectory_online P pre (branch++write++birthPost) false n m T ε G S ω s atDirectory pc live running
  have dirEnd : q.machine.pc = directory.length := by
    have reached : q.machine.pc = pre.length+(initialDirectory false).length := arrived
    simpa only [directory,embedCoreBlock,List.length_append,List.length_map,List.length_nil,Nat.add_zero] using reached
  have qRunning : q.done = false := (congrArg InteractionState.done status).trans running
  have qOne : q.machine.nr 9 = 1 := (control 9 (by decide) (by decide)).trans one
  have generation : q.machine.nr 53 = s.machine.nr 53 := control 53 (by decide) (by decide)
  have choose := initialEmitBranch_online P directory (write++birthPost) birthAt skipAt n m T ε G S ω q
    atBranch dirEnd alive qRunning zero qOne
  simp only [generation,Bool.false_eq_true,if_false] at value
  rw [value,generation] at choose
  let decisionTicks := if s.machine.nr 53 ≤
    s.machine.nm (contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27))
    then 4 else 3
  dsimp only
  have reach : run^[k+decisionTicks] s = run^[decisionTicks] q := by
    rw [Nat.add_comm k,Function.iterate_add_apply]
  rw [reach,choose]
  have zeroAt : q.machine.nr 8 = 0 := zero
  refine ⟨?_,?_,alive,by simp,by simp,by simp [zeroAt],nat,real,?_⟩
  · have qStatus : q = {s with machine := q.machine,work := s.work+k} := status
    have qWork : q.work = s.work+k := congrArg InteractionState.work qStatus
    rw [qWork,Nat.add_assoc]
    generalize {q.machine with pc := _, nr := _} = ram
    rw [qStatus]
  · rw [startBirth,startSkip]
  · intro j safe h46 h48 h53
    simp only [Function.update_of_ne h53,Function.update_of_ne h46]
    rcases safe with rfl|rfl|high
    · exact slot
    · exact width
    · exact control j high h48

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private writeInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private emitInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (labels edges : Graph) (good : Edge → Bool)
    (layout : P = pre++(writeInitialBirth pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (zero : s.machine.nr 8 = 0) (positive : 0 < s.machine.nr 12)
    (parents : s.machine.nr 10 = labels.length) (nrEdges : s.machine.nr 11 = edges.length)
    (data : ∀ i e, (labels++edges)[i]? = some e →
      initialReadEdge s.machine.nm (s.machine.nr 28+s.machine.nr 12*(3*i)) (s.machine.nr 12) = e)
    (flags : ∀ e ∈ edges, good e = true ↔ s.machine.nm
      (contextAddress (s.machine.nr 2) (s.machine.nr 46) (s.machine.nr 56+e.id)) = 0)
    (apart : ∀ i j, s.machine.nr 28+s.machine.nr 12*i ≠ s.machine.nr 30+s.machine.nr 12*j)
    (flagApart : ∀ e ∈ edges, ∀ i, contextAddress (s.machine.nr 2) (s.machine.nr 46) (s.machine.nr 56+e.id) ≠
      s.machine.nr 30+s.machine.nr 12*i),
    let packet := initialBirthPacket (s.machine.nr 27) labels (edges.filter good)
    ∃ ticks ≤ (4*s.machine.nr 2+35)*(2+labels.length+edges.length)+1,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 28 = s.machine.nr 28+s.machine.nr 12*(3*(labels.length+edges.length)) ∧
      t.machine.nr 30 = s.machine.nr 30+s.machine.nr 12*(3*packet.length) ∧
      t.machine.nr 62 = s.machine.nr 62+packet.length ∧ t.machine.rm = s.machine.rm ∧
      (∀ i e, packet[i]? = some e →
        initialReadEdge t.machine.nm (s.machine.nr 30+s.machine.nr 12*(3*i)) (s.machine.nr 12) = e) ∧
      (∀ address, (∀ i < 3*packet.length, address ≠ s.machine.nr 30+s.machine.nr 12*i) →
        t.machine.nm address = s.machine.nm address) ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 9 = 1 ∧
      (∀ j ∈ ([2,12,51,52,53,54,55,56,59,60] : List ℕ), t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(emitInitialBirth pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1),
    ∃ birthPre birthPost skipPre : OnlineProgram,
      P = birthPre++(writeInitialBirth birthPre.length again).map .core++birthPost ∧
      P = embedCoreBlock skipPre skipBirthPayloadCode (.core (.jump again)::post) ∧
      let stamp := s.machine.nr 53
      let desired := s.machine.nm (contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27))
      let ticks := 4*s.machine.nr 2+12+(if stamp ≤ desired then 4 else 3)
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = (if stamp = desired then birthPre.length else skipPre.length) ∧ t.machine.halted = false ∧
      t.machine.nr 46 = stamp ∧ t.machine.nr 53 = stamp-1 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 9 ≤ j) → j ≠ 46 → j ≠ 48 → j ≠ 53 → t.machine.nr j = s.machine.nr j)) :=
  ⟨@writeInitialBirth_online, @initialEmitBirth_dispatch⟩

#print axioms solution
