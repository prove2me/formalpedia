-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_birth_input_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T09:13:37.152551+00:00
-- url     : https://prove2.me/submissions/9c813c52-846a-43e0-8157-d699c75f6b2a

import Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_d3.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_metadata_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private writeUnitWeights from Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private birthHeaderCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthParentSetupCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthEdgeSetupCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthParentsCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthNaturalInputCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthRealSetupCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthAllocateSlotCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthSelectSlotCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthHeadSelectCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

private theorem birthInputImported_childBirthArrays : (∀ (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hη : s.rm (s.nr 18) = η)
    (rows : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧ s.rm (s.nr 18+(j.val+1)) = G[j].weight)
    (emptyN : s.nr 23 = 0) (emptyR : s.nr 24 = 0)
    (space : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56),
    ChildInputArrays s n m η G ([],[])) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem birthInputImported_copyBirthFields_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (sep : s.nr 25+s.nr 30 ≤ s.nr 28),
    let t := (arithmeticStep copyBirthFieldsCode)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = s.nr 25+s.nr 30 ∧
      t.nr 28 = s.nr 28+s.nr 29*s.nr 30 ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 13 → j ≠ 25 → j ≠ 28 → j ≠ 30 → t.nr j = s.nr j) ∧
      ∀ i, t.nm i = if s.nr 25 ≤ i ∧ i < s.nr 25+s.nr 30
        then s.nm (s.nr 28+s.nr 29*(i-s.nr 25)) else s.nm i) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.2.2.2.2.2.2

private theorem birthInputImported_allocateChildInputCode_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let a := s.nr 58
    let L := s.nr 10
    let E := s.nr 11
    let t := (arithmeticStep allocateChildInputCode)^[20] s
    t.pc = 20 ∧ t.halted = false ∧ t.nr 17 = a ∧ t.nr 18 = a ∧
      t.nr 19 = a+(3+3*E) ∧ t.nr 20 = t.nr 19 ∧ t.nr 21 = 3+3*E ∧ t.nr 22 = 1+E ∧
      t.nr 23 = 0 ∧ t.nr 24 = 0 ∧ t.nr 58 = a+childInputCells L E ∧
      t.nm = Function.update (Function.update (Function.update s.nm a L) (a+1) (s.nr 14)) (a+2) E ∧
      t.rm = Function.update s.rm a (s.rr 14) ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.nr j = s.nr j)) :=
  scheduler_child_metadata_specifications.2.2.1

private theorem birthInputImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem birthInputImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem birthInputImported_relocateBranch_add : (∀ (x y : ℕ) (op : ArithmeticInstruction),
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem birthInputImported_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem birthRunBlocks (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false) :
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u) := by
  let afterSetup := (arithmeticStep setup)^[setupTicks] s
  let u := {afterSetup with pc := 0}
  let rest := next.map (relocateBranch setup.length) ++ tail
  let code := setup ++ next.map (relocateBranch setup.length) ++ tail
  let f := arithmeticStep code
  have atSetup : shiftPC setup.length u = afterSetup := by
    change {afterSetup with pc := setup.length+0} = afterSetup
    rw [Nat.add_zero,← reaches]
  have relocateZero (ops : List ArithmeticInstruction) : ops.map (relocateBranch 0) = ops := by
    induction ops with
    | nil => rfl
    | cons op ops ih => cases op <;> simp [relocateBranch,ih]
  have shiftZero (q : ArithmeticState) : shiftPC 0 q = q := by
    cases q
    simp [shiftPC,Nat.zero_add]
  have first : f^[setupTicks] s = shiftPC setup.length u := by
    rw [atSetup]
    have linked := birthInputImported_relocateBranch_liveRun [] setup rest s setupTicks live
    simpa only [List.length_nil,List.nil_append,relocateZero,shiftZero,f,code,rest,afterSetup,
      List.append_assoc] using linked
  change f^[nextTicks+setupTicks] s = _
  rw [Function.iterate_add_apply f nextTicks setupTicks,first]
  exact birthInputImported_relocateBranch_liveRun setup next tail u nextTicks nextLive

private theorem birthInputChecked_arithmeticRun_preserves_register {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r) :
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r := by
  have hStep (q : ArithmeticState) :
      (arithmeticStep p q).nr r = q.nr r ∧ (arithmeticStep p q).rr r = q.rr r := by
    by_cases hh : q.halted = true
    · simp [arithmeticStep, hh]
    · cases hp : p[q.pc]? with
      | none => simp [arithmeticStep, hh, hp]
      | some ins =>
        have hm := List.mem_of_getElem? hp
        have hn := hN ins hm
        have hr := hR ins hm
        cases ins <;> simp [naturalDestination, realDestination] at hn hr <;>
          simp [arithmeticStep, hh, hp, Function.update_apply, Ne.symm]
        all_goals aesop
  induction ticks with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(hStep _).1.trans ih.1, (hStep _).2.trans ih.2⟩

private theorem birthInputChecked_writeUnitWeights_correct (pre post : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (count : ℕ) (hp : s.machine.pc = pre.length)
    (hl : s.machine.halted = false) (hd : s.done = false)
    (left : s.machine.nr 11 = count) (hz : s.machine.nr 8 = 0)
    (ho : s.machine.nr 9 = 1) (unit : s.machine.rr 13 = 1) :
    let P := pre ++ writeUnitWeights pre.length ++ post
    let t := (onlineStep P n m b T ε G dec S ω)^[5*count+1] s
    let dst := s.machine.nr 12
    t = {s with machine := t.machine,work := s.work+5*count+1} ∧
      t.machine.pc = pre.length+5 ∧ t.machine.halted = false ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 11 → j ≠ 12 → t.machine.nr j = s.machine.nr j) ∧
      ∀ i, t.machine.rm i = if dst ≤ i ∧ i < dst+count then 1 else s.machine.rm i := by
  let P := pre ++ writeUnitWeights pre.length ++ post
  let f := onlineStep P n m b T ε G dec S ω
  have fetched (i : ℕ) (hi : i < 5) : P[pre.length+i]? = (writeUnitWeights pre.length)[i]? := by
    dsimp only [P]
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [writeUnitWeights] using hi)]
  have g0 := fetched 0 (by decide)
  simp only [Nat.add_zero] at g0
  induction count generalizing s with
  | zero =>
    change let t := f^[1] s; _
    simp [f,onlineStep,arithmeticStep,List.getElem?_map,hd,hl,hp,g0,writeUnitWeights,left,hz,
      show ∀ i, ¬(s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12) from fun i => by omega]
  | succ count ih =>
    let u : InteractionState := {s with work := s.work+5, machine := {s.machine with
      pc := pre.length
      nr := Function.update (Function.update s.machine.nr 12 (s.machine.nr 12+1)) 11 count
      rm := Function.update s.machine.rm (s.machine.nr 12) 1}}
    have steps : f^[5] s = u := by
      have g1 := fetched 1 (by decide); have g2 := fetched 2 (by decide)
      have g3 := fetched 3 (by decide); have g4 := fetched 4 (by decide)
      simp [f,u,writeUnitWeights,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
        hd,hl,hp,g0,g1,g2,g3,g4,left,hz,ho,unit,Nat.add_assoc]
    have tail := ih u rfl hl hd (by simp [u]) (by simpa [u] using hz) (by simpa [u] using ho) unit
    dsimp only at tail ⊢
    rw [show 5*(count+1)+1 = (5*count+1)+5 by omega,Function.iterate_add_apply,
      show f^[5] s = u from steps]
    obtain ⟨eq,pos,live,nm,rr,regs,mem⟩ := tail
    refine ⟨?_,pos,live,nm,rr,?_,?_⟩
    · rw [eq]
      simp [u,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
    · intro j a c
      exact (regs j a c).trans (by simp [u,a,c])
    · intro i
      rw [mem]
      by_cases atStart : i = s.machine.nr 12
      · subst i
        simp [u]
      · have inside : s.machine.nr 12+1 ≤ i ∧ i < s.machine.nr 12+1+count ↔
            s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12+(count+1) := by omega
        simp only [u,Function.update_of_ne (by decide : (12 : ℕ) ≠ 11),Function.update_self,
          inside,Function.update_of_ne atStart]

private theorem birthInputChecked_birthHeaderCode_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false) :
    let a := s.nr 58
    let L := s.nr 10
    let E := s.nr 11
    let t := (arithmeticStep birthHeaderCode)^[23] s
    t.pc = 23 ∧ t.halted = false ∧ t.nr 17 = a ∧ t.nr 18 = a ∧
      t.nr 19 = a+(3+3*E) ∧ t.nr 20 = t.nr 19 ∧ t.nr 21 = 3+3*E ∧ t.nr 22 = 1+E ∧
      t.nr 23 = 0 ∧ t.nr 24 = 0 ∧ t.nr 58 = a+childInputCells L E ∧
      t.nm = Function.update (Function.update (Function.update s.nm a L) (a+1) E) (a+2) E ∧
      t.rm = Function.update s.rm a (s.rm (s.nr 57)) ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 := by
  let front : List ArithmeticInstruction := [.natConst 8 0,.natAdd 14 11 8,.realLoad 14 57]
  let u : ArithmeticState := {s with
    pc := 0
    nr := Function.update (Function.update s.nr 8 0) 14 (s.nr 11)
    rr := Function.update s.rr 14 (s.rm (s.nr 57))}
  have start : (arithmeticStep birthHeaderCode)^[3] s = shiftPC 3 u := by
    simp [birthHeaderCode,u,shiftPC,arithmeticStep,Function.iterate_succ_apply',pc,live]
  let v := (arithmeticStep allocateChildInputCode)^[20] u
  obtain ⟨pos,hl,pN,pR,pUpN,pUpR,nN,nR,emptyN,emptyR,cursor,header,η,_,zero,one,_⟩ :=
    birthInputImported_allocateChildInputCode_correct u rfl live
  have actual := birthInputImported_relocateBranch_liveRun front allocateChildInputCode [] u 20 hl
  have shape : front ++ allocateChildInputCode.map (relocateBranch front.length) ++ [] = birthHeaderCode := rfl
  rw [shape] at actual
  change (arithmeticStep birthHeaderCode)^[20] (shiftPC 3 u) = shiftPC 3 v at actual
  dsimp only
  rw [show (23 : ℕ) = 20+3 by decide,Function.iterate_add_apply,start,actual]
  exact ⟨congrArg (3+·) pos,hl,pN,pR,pUpN,pUpR,nN,nR,emptyN,emptyR,cursor,header,η,zero,one⟩

private theorem birthInputChecked_birthHeader_preserves (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∉ ([8,9,13,14,17,18,19,20,21,22,23,24,58] : List ℕ)) :
    let t := (arithmeticStep birthHeaderCode)^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j := by
  apply birthInputChecked_arithmeticRun_preserves_register
  · simp [birthHeaderCode,allocateChildInputCode,naturalDestination,List.forall_mem_append] at * <;> tauto
  · simp [birthHeaderCode,allocateChildInputCode,realDestination,List.forall_mem_append] at * <;> tauto


private theorem birthInputChecked_birthParentSetupCode_correct (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 8 = 0) :
    let t := (arithmeticStep birthParentSetupCode)^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 25 = s.nr 19+4 ∧
      t.nr 30 = s.nr 10 ∧ t.nr 29 = 3*s.nr 12 ∧ t.nr 28 = s.nr 28 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr := by
  simp [birthParentSetupCode,arithmeticStep,Function.iterate_succ_apply',pc,live,zero] <;> omega

private theorem birthInputChecked_birthEdgeSetupCode_correct (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 8 = 0) :
    let t := (arithmeticStep birthEdgeSetupCode)^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 25 = s.nr 17+3 ∧
      t.nr 30 = 3*s.nr 11 ∧ t.nr 29 = s.nr 12 ∧ t.nr 28 = s.nr 28 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr := by
  simp [birthEdgeSetupCode,arithmeticStep,Function.iterate_succ_apply',pc,live,zero] <;> omega

private theorem birthInputChecked_birthParents_relocate (base : ℕ) :
    (birthParentsCode 0).map (relocateBranch base) = birthParentsCode base := by
  have linear : (birthHeaderCode ++ birthParentSetupCode).map (relocateBranch base) =
      birthHeaderCode ++ birthParentSetupCode := rfl
  simp only [birthParentsCode,List.map_append,List.map_map,Function.comp_def,Nat.zero_add,birthInputImported_relocateBranch_add,linear]

private theorem birthInputChecked_birthNaturalInput_relocate (base : ℕ) :
    (birthNaturalInputCode 0).map (relocateBranch base) = birthNaturalInputCode base := by
  have linear : birthEdgeSetupCode.map (relocateBranch base) = birthEdgeSetupCode := rfl
  have length : (birthParentsCode 0).length = (birthParentsCode base).length := by
    rw [← birthInputChecked_birthParents_relocate base,List.length_map]
  simp only [birthNaturalInputCode,List.map_append,List.map_map,Function.comp_def,Nat.zero_add,birthInputImported_relocateBranch_add,
    birthInputChecked_birthParents_relocate,linear,List.length_append,length]

private theorem birthInputChecked_birthParentHeader_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false) :
    let code := birthHeaderCode ++ birthParentSetupCode
    let t := (arithmeticStep code)^[28] s
    let a := s.nr 58
    let labelBase := a+(3+3*s.nr 11)+4
    t.pc = code.length ∧ t.halted = false ∧ t.nr 25 = labelBase ∧ t.nr 30 = s.nr 10 ∧
      t.nr 29 = 3*s.nr 12 ∧ t.nr 28 = s.nr 28 ∧
      t.nm = Function.update (Function.update (Function.update s.nm a (s.nr 10)) (a+1) (s.nr 11)) (a+2) (s.nr 11) ∧
      t.rm = Function.update s.rm a (s.rm (s.nr 57)) ∧
      (∀ j, j ∉ ([13,25,29,30] : List ℕ) → t.nr j = ((arithmeticStep birthHeaderCode)^[23] s).nr j) := by
  let code := birthHeaderCode ++ birthParentSetupCode
  let f := arithmeticStep code
  let header := (arithmeticStep birthHeaderCode)^[23] s
  obtain ⟨atParent,parentLive,_,_,labelPtr,_,_,_,_,_,_,nat,real,zero,_⟩ := birthInputChecked_birthHeaderCode_correct s pc live
  have headerLen : birthHeaderCode.length = 23 := rfl
  let u := {header with pc := 0}
  let q := (arithmeticStep birthParentSetupCode)^[5] u
  obtain ⟨position,alive,dest,count,stride,source,outNat,outReal,_⟩ := birthInputChecked_birthParentSetupCode_correct u rfl parentLive zero
  have linear : birthParentSetupCode.map (relocateBranch birthHeaderCode.length) = birthParentSetupCode := rfl
  have done : f^[28] s = shiftPC birthHeaderCode.length q := by
    simpa only [linear,List.append_nil,f,code,q] using
      birthRunBlocks birthHeaderCode birthParentSetupCode [] s 23 5 parentLive (atParent.trans headerLen.symm) alive
  dsimp only
  rw [show (arithmeticStep code)^[28] s = _ from done]
  refine ⟨?_,alive,?_,?_,?_,?_,outNat.trans nat,outReal.trans real,?_⟩
  · exact congrArg (birthHeaderCode.length+·) position
  · change q.nr 25 = _
    rw [dest,show u.nr 19 = _ from labelPtr]
  · exact count.trans (birthInputChecked_birthHeader_preserves s 23 10 (by decide)).1
  · exact stride.trans (congrArg (3*·) (birthInputChecked_birthHeader_preserves s 23 12 (by decide)).1)
  · exact source.trans (birthInputChecked_birthHeader_preserves s 23 28 (by decide)).1
  · intro j safe
    exact (birthInputChecked_arithmeticRun_preserves_register (p := birthParentSetupCode) (s := u) (r := j) 5
      (by simp [birthParentSetupCode,naturalDestination] at * <;> tauto)
      (by simp [birthParentSetupCode,realDestination])).1


private theorem birthInputChecked_birthParentCopy_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (room : s.nr 58+childInputCells (s.nr 10) (s.nr 11) ≤ s.nr 28) :
    let code := birthParentsCode 0
    let t := (arithmeticStep code)^[7*s.nr 10+31] s
    let a := s.nr 58
    let first := a+(3+3*s.nr 11)+4
    let header := Function.update (Function.update (Function.update s.nm a (s.nr 10)) (a+1) (s.nr 11)) (a+2) (s.nr 11)
    t.pc = code.length ∧ t.halted = false ∧ t.nr 28 = s.nr 28+(3*s.nr 12)*s.nr 10 ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧ t.rm = Function.update s.rm a (s.rm (s.nr 57)) ∧
      (∀ i, t.nm i = if first ≤ i ∧ i < first+s.nr 10 then
        header (s.nr 28+(3*s.nr 12)*(i-first)) else header i) ∧
      (∀ j, j ∉ ([8,9,13,25,28,29,30] : List ℕ) → t.nr j = ((arithmeticStep birthHeaderCode)^[23] s).nr j) := by
  let setup := birthHeaderCode ++ birthParentSetupCode
  let code := setup ++ copyBirthFieldsCode.map (relocateBranch setup.length)
  let h := (arithmeticStep setup)^[28] s
  let u := {h with pc := 0}
  obtain ⟨reaches,alive,dest,count,stride,cursor,nat,real,headerKeep⟩ := birthInputChecked_birthParentHeader_correct s pc live
  have enough : u.nr 25+u.nr 30 ≤ u.nr 28 := by
    change h.nr 25+h.nr 30 ≤ h.nr 28
    rw [show h.nr 25 = _ from dest,show h.nr 30 = _ from count,show h.nr 28 = _ from cursor]
    unfold childInputCells at room
    omega
  let q := (arithmeticStep copyBirthFieldsCode)^[7*s.nr 10+3] u
  have count' : u.nr 30 = s.nr 10 := count
  have copy := birthInputImported_copyBirthFields_correct u rfl alive enough
  dsimp only at copy
  rw [count'] at copy
  obtain ⟨position,stillLive,_,next,outReal,_,zero,one,copyKeep,outNat⟩ := copy
  have steps := birthRunBlocks setup copyBirthFieldsCode [] s 28 (7*s.nr 10+3) alive reaches stillLive
  dsimp only at steps
  rw [List.append_nil] at steps
  have finished : (arithmeticStep code)^[7*s.nr 10+31] s = shiftPC setup.length q := steps
  dsimp only
  rw [show (arithmeticStep (birthParentsCode 0))^[7*s.nr 10+31] s = _ from finished]
  refine ⟨?_,stillLive,?_,zero,one,outReal.trans real,?_,?_⟩
  · exact congrArg (setup.length+·) position
  · change q.nr 28 = _
    rw [show q.nr 28 = _ from next,show u.nr 28 = _ from cursor,show u.nr 29 = _ from stride]
  · intro i
    change q.nm i = _
    rw [show q.nm i = _ from outNat i,show u.nr 25 = _ from dest,show u.nr 28 = _ from cursor,
      show u.nr 29 = _ from stride, show u.nm = _ from nat]
  · intro j safe
    have h (k : ℕ) (hk : k ∈ ([8,9,13,25,28,29,30] : List ℕ)) : j ≠ k := by
      intro eq
      exact safe (eq.symm ▸ hk)
    exact (copyKeep j (h 8 (by decide)) (h 9 (by decide)) (h 13 (by decide))
      (h 25 (by decide)) (h 28 (by decide)) (h 30 (by decide))).trans
      (headerKeep j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at *; tauto))

private theorem birthInputChecked_birthEdgeHeader_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (room : s.nr 58+childInputCells (s.nr 10) (s.nr 11) ≤ s.nr 28) :
    let before := birthParentsCode 0
    let parents := (arithmeticStep before)^[7*s.nr 10+31] s
    let code := before ++ birthEdgeSetupCode
    let t := (arithmeticStep code)^[7*s.nr 10+36] s
    t.pc = code.length ∧ t.halted = false ∧ t.nr 25 = s.nr 58+3 ∧
      t.nr 30 = 3*s.nr 11 ∧ t.nr 29 = s.nr 12 ∧ t.nr 28 = s.nr 28+(3*s.nr 12)*s.nr 10 ∧
      t.nm = parents.nm ∧ t.rm = parents.rm ∧
      (∀ j, j ∉ ([13,25,29,30] : List ℕ) → t.nr j = parents.nr j) := by
  let before := birthParentsCode 0
  let parents := (arithmeticStep before)^[7*s.nr 10+31] s
  let u := {parents with pc := 0}
  let code := before ++ birthEdgeSetupCode
  let q := (arithmeticStep birthEdgeSetupCode)^[5] u
  obtain ⟨position,alive,cursor,zero,_,_,_,keep⟩ := birthInputChecked_birthParentCopy_correct s pc live room
  obtain ⟨_,_,base,_,_,_,_,_,_,_,_,_,_,_,_⟩ := birthInputChecked_birthHeaderCode_correct s pc live
  obtain ⟨atEdges,stillLive,dst,count,stride,src,nat,real,_⟩ := birthInputChecked_birthEdgeSetupCode_correct u rfl alive zero
  have linear : birthEdgeSetupCode.map (relocateBranch before.length) = birthEdgeSetupCode := rfl
  have loaded : (arithmeticStep code)^[7*s.nr 10+36] s = shiftPC before.length q := by
    have steps := birthRunBlocks before birthEdgeSetupCode [] s (7*s.nr 10+31) 5 alive position stillLive
    simpa only [code,q,List.append_nil,linear,show 5+(7*s.nr 10+31) = 7*s.nr 10+36 by omega] using steps
  dsimp only
  rw [show (arithmeticStep code)^[7*s.nr 10+36] s = _ from loaded]
  refine ⟨congrArg (before.length+·) atEdges,stillLive,?_,?_, stride.trans ?_,src.trans cursor,nat,real,?_⟩
  · exact dst.trans (congrArg (·+3) ((keep 17 (by decide)).trans base))
  · exact count.trans (congrArg (3*·) ((keep 11 (by decide)).trans (birthInputChecked_birthHeader_preserves s 23 11 (by decide)).1))
  · exact (keep 12 (by decide)).trans (birthInputChecked_birthHeader_preserves s 23 12 (by decide)).1
  · intro j safe
    exact (birthInputChecked_arithmeticRun_preserves_register (p := birthEdgeSetupCode) (s := u) (r := j) 5
      (by simp [birthEdgeSetupCode,naturalDestination] at * <;> tauto)
      (by simp [birthEdgeSetupCode,realDestination])).1

private theorem birthInputChecked_birthNaturalInput_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (room : s.nr 58+childInputCells (s.nr 10) (s.nr 11) ≤ s.nr 28) :
    let parents := (arithmeticStep (birthParentsCode 0))^[7*s.nr 10+31] s
    let t := (arithmeticStep (birthNaturalInputCode 0))^[7*s.nr 10+21*s.nr 11+39] s
    let a := s.nr 58
    let edgeStart := s.nr 28+(3*s.nr 12)*s.nr 10
    t.pc = (birthNaturalInputCode 0).length ∧ t.halted = false ∧
    t.nr 8 = 0 ∧ t.nr 9 = 1 ∧ t.nr 29 = s.nr 12 ∧
    t.nr 28 = edgeStart+s.nr 12*(3*s.nr 11) ∧ t.rm = parents.rm ∧
    (∀ i, t.nm i = if a+3 ≤ i ∧ i < a+3+3*s.nr 11 then
      parents.nm (edgeStart+s.nr 12*(i-(a+3))) else parents.nm i) ∧
    (∀ j, j ∉ ([8,9,13,25,28,29,30] : List ℕ) → t.nr j = parents.nr j) := by
  let setup := birthParentsCode 0 ++ birthEdgeSetupCode
  let head := (arithmeticStep setup)^[7*s.nr 10+36] s
  let u := {head with pc := 0}
  let q := (arithmeticStep copyBirthFieldsCode)^[7*(3*s.nr 11)+3] u
  obtain ⟨position,alive,dst,count,stride,cursor,nat,real,keep⟩ := birthInputChecked_birthEdgeHeader_correct s pc live room
  have separate : u.nr 25+u.nr 30 ≤ u.nr 28 := by
    change head.nr 25+head.nr 30 ≤ head.nr 28
    rw [show head.nr 25 = _ from dst,show head.nr 30 = _ from count,show head.nr 28 = _ from cursor]
    unfold childInputCells at room
    omega
  have localCopy := birthInputImported_copyBirthFields_correct u rfl alive separate
  dsimp only at localCopy
  rw [show u.nr 30 = 3*s.nr 11 from count] at localCopy
  obtain ⟨atExit,stillLive,_,after,realOut,_,zero,one,keepOut,mem⟩ := localCopy
  have steps := birthRunBlocks setup copyBirthFieldsCode [] s (7*s.nr 10+36) (7*(3*s.nr 11)+3) alive position stillLive
  have loaded : (arithmeticStep (birthNaturalInputCode 0))^[7*s.nr 10+21*s.nr 11+39] s = shiftPC setup.length q := by
    simpa only [birthNaturalInputCode,setup,q,List.append_nil,Nat.zero_add,
      show (7*(3*s.nr 11)+3)+(7*s.nr 10+36) = 7*s.nr 10+21*s.nr 11+39 by omega] using steps
  dsimp only
  rw [loaded]
  refine ⟨congrArg (setup.length+·) atExit,stillLive,zero,one,?_,?_,realOut.trans real,?_,?_⟩
  · exact (keepOut 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans stride
  · change q.nr 28 = _
    rw [show q.nr 28 = _ from after,show u.nr 28 = _ from cursor,show u.nr 29 = _ from stride]
  · intro i
    change q.nm i = _
    rw [show q.nm i = _ from mem i,show u.nr 25 = _ from dst,show u.nr 28 = _ from cursor,
      show u.nr 29 = _ from stride,show u.nm = _ from nat]
  · intro j safe
    have h (k : ℕ) (hk : k ∈ ([8,9,13,25,28,29,30] : List ℕ)) : j ≠ k := by
      intro eq
      exact safe (eq.symm ▸ hk)
    exact (keepOut j (h 8 (by decide)) (h 9 (by decide)) (h 13 (by decide)) (h 25 (by decide))
      (h 28 (by decide)) (h 30 (by decide))).trans
      (keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at *; tauto))

private theorem birthInputChecked_birthRealSetupCode_correct (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (one : s.nr 9 = 1) :
    let t := (arithmeticStep birthRealSetupCode)^[2] s
    t.pc = 2 ∧ t.halted = false ∧ t.nr 12 = s.nr 18+1 ∧ t.rr 13 = 1 ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ (∀ j, j ≠ 12 → t.nr j = s.nr j) := by
  simp [birthRealSetupCode,arithmeticStep,Function.iterate_succ_apply',pc,live,one]
  intro j safe
  simp [safe]

private theorem birthInputChecked_birthWeightStart_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (room : s.nr 58+childInputCells (s.nr 10) (s.nr 11) ≤ s.nr 28) :
    let natural := (arithmeticStep (birthNaturalInputCode 0))^[7*s.nr 10+21*s.nr 11+39] s
    let setup := birthNaturalInputCode 0 ++ birthRealSetupCode
    let t := (arithmeticStep setup)^[7*s.nr 10+21*s.nr 11+41] s
    t.pc = setup.length ∧ t.halted = false ∧ t.nr 12 = s.nr 58+1 ∧ t.rr 13 = 1 ∧
    t.nr 11 = s.nr 11 ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧ t.nr 29 = s.nr 12 ∧
    t.nm = natural.nm ∧ t.rm = natural.rm ∧ (∀ j, j ≠ 12 → t.nr j = natural.nr j) := by
  let before := birthNaturalInputCode 0
  let natural := (arithmeticStep before)^[7*s.nr 10+21*s.nr 11+39] s
  let u := {natural with pc := 0}
  let q := (arithmeticStep birthRealSetupCode)^[2] u
  let setup := before ++ birthRealSetupCode
  obtain ⟨position,alive,zero,one,stride,_,_,_,keep⟩ := birthInputChecked_birthNaturalInput_correct s pc live room
  obtain ⟨_,_,_,_,_,_,_,parentKeep⟩ := birthInputChecked_birthParentCopy_correct s pc live room
  obtain ⟨_,_,_,realBase,_,_,_,_,_,_,_,_,_,_,_⟩ := birthInputChecked_birthHeaderCode_correct s pc live
  obtain ⟨next,stillLive,weight,unit,nat,real,regs⟩ := birthInputChecked_birthRealSetupCode_correct u rfl alive one
  have linear : birthRealSetupCode.map (relocateBranch before.length) = birthRealSetupCode := rfl
  have loaded : (arithmeticStep setup)^[7*s.nr 10+21*s.nr 11+41] s = shiftPC before.length q := by
    have step := birthRunBlocks before birthRealSetupCode [] s (7*s.nr 10+21*s.nr 11+39) 2 alive position stillLive
    simpa only [setup,q,linear,List.append_nil,show 2+(7*s.nr 10+21*s.nr 11+39) = 7*s.nr 10+21*s.nr 11+41 by omega] using step
  dsimp only
  rw [show (arithmeticStep setup)^[7*s.nr 10+21*s.nr 11+41] s = _ from loaded]
  refine ⟨congrArg (before.length+·) next,stillLive,?_,unit,?_,(regs 8 (by decide)).trans zero,
    (regs 9 (by decide)).trans one,(regs 29 (by decide)).trans stride,nat,real,regs⟩
  · exact weight.trans (congrArg (·+1) ((keep 18 (by decide)).trans ((parentKeep 18 (by decide)).trans realBase)))
  · exact (regs 11 (by decide)).trans ((keep 11 (by decide)).trans
      ((parentKeep 11 (by decide)).trans (birthInputChecked_birthHeader_preserves s 23 11 (by decide)).1))

private theorem birthInputChecked_birth_buffer_bounds {start labels edges reserved : ℕ}
    (room : start+childInputCells labels edges ≤ reserved) :
    start+(3+3*edges) ≤ reserved ∧ start+(1+edges) ≤ reserved ∧
      (start+(3+3*edges)+4)+labels ≤ reserved := by
  unfold childInputCells at room
  omega

set_option maxHeartbeats 1400000 in
private theorem birthInputChecked_schedulerBirthCode_loaded (pre post : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (room : s.machine.nr 58+childInputCells (s.machine.nr 10) (s.machine.nr 11) ≤ s.machine.nr 28) :
    let P := pre ++ schedulerBirthCode pre.length ++ post
    let initial := {s.machine with pc := 0}
    let natural := (arithmeticStep (birthNaturalInputCode 0))^[7*initial.nr 10+21*initial.nr 11+39] initial
    let ticks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(schedulerBirthCode pre.length).length ∧ t.machine.halted = false ∧
    t.machine.nm = natural.nm ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    (∀ j, j ≠ 11 → j ≠ 12 → t.machine.nr j = natural.nr j) ∧
    (∀ i, t.machine.rm i = if s.machine.nr 58+1 ≤ i ∧ i < s.machine.nr 58+1+s.machine.nr 11 then 1 else natural.rm i) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j ≥ 64, t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j) := by
  let base := pre.length
  let P := pre ++ schedulerBirthCode base ++ post
  let run := onlineStep P n m 0 T ε G false S ω
  let localCode := birthNaturalInputCode 0 ++ birthRealSetupCode
  let before := birthNaturalInputCode base ++ birthRealSetupCode
  let start := {s with machine := {s.machine with pc := 0}}
  let initial := 7*s.machine.nr 10+21*s.machine.nr 11+41
  let w := (arithmeticStep localCode)^[initial] start.machine
  let front := pre ++ before.map OnlineInstruction.core
  let last : OnlineInstruction := .core (.natAdd 12 29 8)
  let weight := writeUnitWeights front.length
  have located : localCode.map (relocateBranch base) = before := by
    have linear : birthRealSetupCode.map (relocateBranch base) = birthRealSetupCode := rfl
    simp only [localCode,before,List.map_append,birthInputChecked_birthNaturalInput_relocate,linear]
  have frontLen : front.length = base+localCode.length := by
    rw [show front.length = base+before.length by simp only [front,base,List.length_append,List.length_map]]
    rw [← located,List.length_map]
  have block : P = front ++ weight ++ (last::post) := by
    have weightAt : front.length = base+before.length := by simp [front,base]
    simp only [P,front,weight,weightAt,schedulerBirthCode,before,last,List.append_assoc,List.singleton_append]
  obtain ⟨wPc,wLive,wCursor,wUnit,wCount,wZero,wOne,wStride,wNat,wReal,wKeep⟩ :=
    birthInputChecked_birthWeightStart_correct start.machine rfl live room
  let ready := {s with machine := shiftPC base w,work := s.work+initial}
  have atEntry : {start with machine := shiftPC base start.machine} = s := by
    change {s with machine := {s.machine with pc := base+0}} = s
    simp only [base,Nat.add_zero,← pc]
  have embedded : embedCoreBlock pre localCode (weight++(last::post)) = P := by
    rw [block]
    change pre ++ localCode.map (fun ins => OnlineInstruction.core (relocateBranch base ins)) ++
      (weight ++ last::post) = front ++ weight ++ last::post
    have mapped := congrArg (List.map OnlineInstruction.core) located
    simp only [List.map_map,Function.comp_def] at mapped
    rw [mapped]
    simp only [front,List.append_assoc]
  have first : run^[initial] s = ready := by
    have execute := birthInputImported_embedCoreBlock_liveRun pre localCode (weight++(last::post)) n m 0 T ε G false S ω start
      initial running wLive
    rw [atEntry,embedded] at execute
    exact execute
  have readyPC : ready.machine.pc = front.length := (congrArg (base+·) wPc).trans frontLen.symm
  let middle := 5*s.machine.nr 11+1
  let u := run^[middle] ready
  have writing := birthInputChecked_writeUnitWeights_correct front (last::post) n m 0 T ε G false S ω ready
    (s.machine.nr 11) readyPC wLive running wCount wZero wOne wUnit
  dsimp only at writing
  rw [← block] at writing
  obtain ⟨work,atLast,stillLive,nat,realRegs,keep,real⟩ := writing
  change u = {ready with machine := u.machine,work := ready.work+5*s.machine.nr 11+1} at work
  change u.machine.halted = false at stillLive
  have fetch : P[u.machine.pc]? = some last := by
    rw [show u.machine.pc = front.length+5 from atLast,block,List.append_assoc,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    have words : weight.length = 5 := rfl
    rw [List.getElem?_append_right words.le,words,Nat.sub_self] <;> rfl
  have coreFetch : (onlineCoreCode P)[u.machine.pc]? = some (.natAdd 12 29 8) := by
    rw [onlineCoreCode,List.getElem?_map,fetch]
    rfl
  have uRunning : u.done = false := (congrArg InteractionState.done work).trans running
  let resultMachine : ArithmeticState := {
    u.machine with
    pc := u.machine.pc+1
    nr := Function.update u.machine.nr 12 (u.machine.nr 29+u.machine.nr 8)
  }
  let t : InteractionState := {u with machine := resultMachine,work := u.work+1}
  have lastRun : run u = t := by
    rw [show run u = _ from birthInputImported_onlineStep_core_fetch P n m 0 T ε G false S ω u (.natAdd 12 29 8)
      uRunning stillLive fetch]
    simp [arithmeticStep,stillLive,coreFetch,t,resultMachine]
  have allSteps : run^[7*s.machine.nr 10+26*s.machine.nr 11+43] s = t := by
    rw [show 7*s.machine.nr 10+26*s.machine.nr 11+43 = 1+(middle+initial) by dsimp [middle,initial]; omega,
      Function.iterate_add_apply run 1,Function.iterate_add_apply run middle,Function.iterate_one,first,lastRun]
  have controls (j : ℕ) (h11 : j ≠ 11) (h12 : j ≠ 12) : t.machine.nr j = ready.machine.nr j := by
    change Function.update u.machine.nr 12 (u.machine.nr 29+u.machine.nr 8) j = ready.machine.nr j
    rw [Function.update_of_ne h12]
    exact keep j h11 h12
  change let result := run^[7*s.machine.nr 10+26*s.machine.nr 11+43] s; _
  dsimp only
  rw [allSteps]
  have highLocal (j : ℕ) (high : 62 ≤ j) : w.nr j = s.machine.nr j ∧ w.rr j = s.machine.rr j := by
    let below : Option ℕ → Bool := fun dst => match dst with | none => true | some r => decide (r < 62)
    have safe : localCode.all (fun op => below (naturalDestination op) && below (realDestination op)) = true := by decide
    have destinations (op : ArithmeticInstruction) (member : op ∈ localCode) :
        naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
      have found := List.all_eq_true.mp safe op member
      constructor <;> intro eq <;> rw [eq] at found <;> simp [below,not_lt.mpr high] at found
    exact birthInputChecked_arithmeticRun_preserves_register initial (fun op h => (destinations op h).1) (fun op h => (destinations op h).2)
  refine ⟨?_,?_,stillLive,nat.trans wNat,?_,?_,?_,(congrFun realRegs 62).trans (highLocal 62 (by decide)).2,?_⟩
  · have time : u.work+1 = s.work+(7*s.machine.nr 10+26*s.machine.nr 11+43) := by
      have charge := congrArg InteractionState.work work
      change u.work = s.work+initial+5*s.machine.nr 11+1 at charge
      dsimp only [initial] at charge
      omega
    change {u with machine := t.machine,work := u.work+1} = _
    rw [time,work] <;> rfl
  · have length : (schedulerBirthCode base).length = before.length+6 := by
      simp [schedulerBirthCode,before,writeUnitWeights] <;> omega
    have beforeLen : before.length = localCode.length := by rw [← located,List.length_map]
    change u.machine.pc+1 = _
    rw [show u.machine.pc = _ from atLast,length,frontLen,beforeLen]
    omega
  · change u.machine.nr 29+u.machine.nr 8 = _
    rw [show u.machine.nr 29 = _ from keep 29 (by decide) (by decide),
      show u.machine.nr 8 = _ from keep 8 (by decide) (by decide),
      show ready.machine.nr 29 = _ from wStride,show ready.machine.nr 8 = _ from wZero,Nat.add_zero]
  · intro j h11 h12
    exact (controls j h11 h12).trans (wKeep j h12)
  · intro i
    simpa only [show ready.machine.nr 12 = _ from wCursor,show ready.machine.rm = _ from wReal] using real i
  · intro j high
    have controls' := highLocal j (by omega)
    exact ⟨(controls j (by omega) (by omega)).trans controls'.1,(congrFun realRegs j).trans controls'.2⟩

private theorem birthInputChecked_SchedulerBirthInputBlock_preserve {base endAt labels : ℕ} {s t : ArithmeticState}
    (block : SchedulerBirthInputBlock base endAt labels s)
    (registers : ∀ j, 17 ≤ j → j ≤ 24 → t.nr j = s.nr j) :
    SchedulerBirthInputBlock base endAt labels t := by
  refine ⟨?_,?_,?_⟩
  · intro j lo hi
    rw [registers j lo (by omega),registers (j+4) (by omega) (by omega)]
    exact block.arrays j lo hi
  · simpa only [registers 17 (by decide) (by decide),registers 21 (by decide) (by decide),
      registers 19 (by decide) (by decide)] using block.beforeUpdate
  · simpa only [registers 19 (by decide) (by decide)] using block.labelEnd

private theorem birthInputChecked_schedulerBirthCode_inputArrays (pre post : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (parents : List ℕ) (piece : Graph)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece) :
    let P := pre ++ schedulerBirthCode pre.length ++ post
    let ticks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(schedulerBirthCode pre.length).length ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[]) ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 27 = s.machine.nr 27 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length piece.length ∧
    (∀ i, s.machine.nr 56 ≤ i → t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ j, j ∈ ([1,2,38,40,41,57,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j ≥ 64, t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j) ∧
    t.machine.nr 28 = s.machine.nr 28+(parents.length+piece.length)*(3*s.machine.nr 12) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    t.machine.nr 19+4+parents.length ≤ t.machine.nr 56 ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length piece.length)
      parents.length t.machine := by
  let src := {s.machine with pc := 0}
  let a := src.nr 58
  let E := piece.length
  let L := parents.length
  let parentBase := a+(3+3*E)+4
  let edgeBase := src.nr 28+(3*src.nr 12)*L
  let headers := Function.update (Function.update (Function.update src.nm a L) (a+1) E) (a+2) E
  let header := (arithmeticStep birthHeaderCode)^[23] src
  let copied := (arithmeticStep (birthParentsCode 0))^[7*src.nr 10+31] src
  let natural := (arithmeticStep (birthNaturalInputCode 0))^[7*src.nr 10+21*src.nr 11+39] src
  let t := (onlineStep (pre ++ schedulerBirthCode pre.length ++ post) n m 0 T ε G false S ω)^[7*src.nr 10+26*src.nr 11+43] s
  have labels : src.nr 10 = L := payload.countParents
  have edges : src.nr 11 = E := payload.countEdges
  have edgeCount : s.machine.nr 11 = E := edges
  have reserved : a+childInputCells L E ≤ src.nr 56 := payload.room
  have room : a+childInputCells (src.nr 10) (src.nr 11) ≤ src.nr 28 := by
    rw [labels,edges]
    exact reserved.trans payload.source
  obtain ⟨status,arrives,alive,tNat,_,keep,tReal,seed,registers⟩ := birthInputChecked_schedulerBirthCode_loaded pre post n m T ε G S ω s
    pc live running room
  obtain ⟨_,_,nbase,rbase,updateBase,updateReal,nLen,rLen,emptyN,emptyR,freeCursor,_,_,_,_⟩ :=
    birthInputChecked_birthHeaderCode_correct src rfl live
  obtain ⟨_,_,_,_,_,parentReal,parentMem,parentKeep⟩ := birthInputChecked_birthParentCopy_correct src rfl live room
  obtain ⟨_,_,_,_,_,cursorEnd,naturalReal,edgeMem,naturalKeep⟩ := birthInputChecked_birthNaturalInput_correct src rfl live room
  have reg (j : ℕ) (h11 : j ≠ 11) (h12 : j ≠ 12)
      (safe : j ∉ ([8,9,13,25,28,29,30] : List ℕ)) : t.machine.nr j = header.nr j :=
    (keep j h11 h12).trans ((naturalKeep j safe).trans (parentKeep j safe))
  have h17 : t.machine.nr 17 = a := (reg 17 (by decide) (by decide) (by decide)).trans nbase
  have h18 : t.machine.nr 18 = a := (reg 18 (by decide) (by decide) (by decide)).trans rbase
  have h19 : t.machine.nr 19 = a+(3+3*E) := (reg 19 (by decide) (by decide) (by decide)).trans (by rwa [← edges])
  have h20 : t.machine.nr 20 = t.machine.nr 19 :=
    (reg 20 (by decide) (by decide) (by decide)).trans (updateReal.trans (reg 19 (by decide) (by decide) (by decide)).symm)
  have h21 : t.machine.nr 21 = 3*E+3 := by
    rw [reg 21 (by decide) (by decide) (by decide),nLen,edges]
    omega
  have h22 : t.machine.nr 22 = E+1 := by
    rw [reg 22 (by decide) (by decide) (by decide),rLen,edges]
    omega
  have h23 : t.machine.nr 23 = 0 := (reg 23 (by decide) (by decide) (by decide)).trans emptyN
  have h24 : t.machine.nr 24 = 0 := (reg 24 (by decide) (by decide) (by decide)).trans emptyR
  have h56 : t.machine.nr 56 = src.nr 56 := (reg 56 (by decide) (by decide) (by decide)).trans
    (birthInputChecked_birthHeader_preserves src 23 56 (by decide)).1
  have copiedAt (i : ℕ) : copied.nm i = if parentBase ≤ i ∧ i < parentBase+L then
      headers (src.nr 28+(3*src.nr 12)*(i-parentBase)) else headers i := by
    simpa only [copied,labels,edges,parentBase,L,E,a,headers] using parentMem i
  have natAt (i : ℕ) : t.machine.nm i = if a+3 ≤ i ∧ i < a+3+3*E then
      copied.nm (edgeBase+src.nr 12*(i-(a+3))) else copied.nm i := by
    rw [show t.machine.nm = natural.nm from tNat]
    simpa only [natural,copied,labels,edges,edgeBase,L,E,a] using edgeMem i
  have sourceOutside (i : ℕ) (outside : src.nr 56 ≤ i) : copied.nm i = src.nm i := by
    have axis : parentBase+L ≤ src.nr 56 := by
      dsimp [parentBase]
      unfold childInputCells at reserved
      omega
    have above : a+2 < i := by
      have space := reserved.trans outside
      unfold childInputCells at space
      omega
    rw [copiedAt,if_neg (by omega)]
    simp [headers,Function.update_of_ne (show i ≠ a by omega),
      Function.update_of_ne (show i ≠ a+1 by omega),Function.update_of_ne (show i ≠ a+2 by omega)]
  have loadField (j k : ℕ) (inside : j < E) (field : k < 3) :
      t.machine.nm (a+3+(3*j+k)) = src.nm (edgeBase+src.nr 12*(3*j+k)) := by
    rw [natAt,if_pos (by omega),Nat.add_sub_cancel_left,sourceOutside]
    exact payload.source.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have headerAt (k : ℕ) (hk : k < 3) : t.machine.nm (a+k) = headers (a+k) := by
    rw [natAt,if_neg (by omega),copiedAt,if_neg (by dsimp [parentBase]; omega)]
  have realAt (i : ℕ) : t.machine.rm i = if a+1 ≤ i ∧ i < a+1+E then 1 else copied.rm i := by
    have observed := tReal i
    change t.machine.rm i = (if a+1 ≤ i ∧ i < a+1+src.nr 11 then 1 else natural.rm i) at observed
    have same : natural.rm = copied.rm := naturalReal
    rw [edges,same] at observed
    exact observed
  have layoutRoom : ∀ j, 17 ≤ j → j ≤ 20 → t.machine.nr j+t.machine.nr (j+4) ≤ t.machine.nr 56 := by
    intro j lo hi
    obtain ⟨naturalRoom,realRoom,parentRoom⟩ := birthInputChecked_birth_buffer_bounds reserved
    interval_cases j
    · rw [h17,h21,h56]; omega
    · rw [h18,h22,h56]; omega
    · rw [h19,h23,h56]; omega
    · rw [h20,h19,h24,h56]; omega
  refine ⟨status,arrives,alive,?_,?_,?_,h56,?_,?_,?_,seed,registers,?_,?_,?_,?_,?_⟩
  · refine birthInputImported_childBirthArrays t.machine L E (src.rm (src.nr 57)) piece h21 h22 ?_ ?_ ?_ ?_ ?_ h23 h24 layoutRoom
    · rw [h17]
      simpa [headers] using headerAt 0 (by decide)
    · rw [h17,headerAt 1 (by decide)]
      simp [headers]
    · rw [h17,headerAt 2 (by decide)]
      simp [headers,E]
    · rw [h18,realAt,if_neg (by omega),show copied.rm = _ from parentReal]
      simp [a]
    · intro j
      obtain ⟨idAt,fromAt,toAt⟩ := payload.edgeFields j
      have inside : j.val < E := j.isLt
      refine ⟨?_,?_,?_,?_⟩
      · rw [show t.machine.nr 17+(3*j.val+3) = a+3+(3*j.val+0) by omega,
          loadField j.val 0 inside (by decide),Nat.add_zero]
        exact idAt
      · rw [show t.machine.nr 17+(3*j.val+4) = a+3+(3*j.val+1) by omega,
          loadField j.val 1 inside (by decide)]
        exact fromAt
      · rw [show t.machine.nr 17+(3*j.val+5) = a+3+(3*j.val+2) by omega,
          loadField j.val 2 inside (by decide)]
        exact toAt
      · rw [h18,realAt,if_pos (by omega)]
        exact (payload.unweighted _ (List.getElem_mem j.isLt)).symm
  · refine ⟨rfl,?_⟩
    intro j inside
    have index : j < L := inside
    rw [h19,show a+(3+3*E)+4+j = parentBase+j from rfl,natAt,if_neg (by dsimp [parentBase]; omega),
      copiedAt,if_pos (by omega),Nat.add_sub_cancel_left]
    have away : a+2 < src.nr 28+(3*src.nr 12)*j := by
      have space := (reserved.trans payload.source).trans
        (Nat.le_add_right (src.nr 28) ((3*src.nr 12)*j))
      unfold childInputCells at space
      omega
    simp only [headers,Function.update_of_ne (by omega : src.nr 28+(3*src.nr 12)*j ≠ a+2),
      Function.update_of_ne (by omega : src.nr 28+(3*src.nr 12)*j ≠ a+1),
      Function.update_of_ne (by omega : src.nr 28+(3*src.nr 12)*j ≠ a)]
    exact payload.parentFields ⟨j,index⟩
  · exact (reg 27 (by decide) (by decide) (by decide)).trans (birthInputChecked_birthHeader_preserves src 23 27 (by decide)).1
  · have cursor := (reg 58 (by decide) (by decide) (by decide)).trans freeCursor
    change t.machine.nr 58 = a+childInputCells (src.nr 10) (src.nr 11) at cursor
    simpa only [labels,edges] using cursor
  · intro i outside
    have space := reserved.trans (show src.nr 56 ≤ i from outside)
    unfold childInputCells at space
    have noEdges : ¬(a+3 ≤ i ∧ i < a+3+3*E) := by
      omega
    have noWeights : ¬(a+1 ≤ i ∧ i < a+1+E) := by
      omega
    have above : i ≠ a := by omega
    refine ⟨?_,?_⟩
    · rw [natAt,if_neg noEdges]
      exact sourceOutside i outside
    · rw [realAt,if_neg noWeights,show copied.rm = _ from parentReal,Function.update_of_ne above]
  · intro j inList
    have safe (r : ℕ) (none : r ∉ ([1,2,38,40,41,57,59,60,61,63] : List ℕ)) : j ≠ r := by
      intro eq
      exact none (eq ▸ inList)
    have shiftSafe : j ∉ ([8,9,13,25,28,29,30] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨safe 8 (by decide),safe 9 (by decide),safe 13 (by decide),safe 25 (by decide),
        safe 28 (by decide),safe 29 (by decide),safe 30 (by decide)⟩
    have headerSafe : j ∉ ([8,9,13,14,17,18,19,20,21,22,23,24,58] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨safe 8 (by decide),safe 9 (by decide),safe 13 (by decide),safe 14 (by decide),safe 17 (by decide),
        safe 18 (by decide),safe 19 (by decide),safe 20 (by decide),safe 21 (by decide),safe 22 (by decide),
        safe 23 (by decide),safe 24 (by decide),safe 58 (by decide)⟩
    exact (reg j (safe 11 (by decide)) (safe 12 (by decide)) shiftSafe).trans
      (birthInputChecked_birthHeader_preserves src 23 j headerSafe).1
  · rw [keep 28 (by decide) (by decide),cursorEnd,labels,edges]
    change s.machine.nr 28+3*s.machine.nr 12*L+s.machine.nr 12*(3*E) = _
    ring
  · intro i below
    change i < a at below
    refine ⟨?_,?_⟩
    · rw [natAt,if_neg (by omega),copiedAt,if_neg (by dsimp [parentBase]; omega)]
      simp [headers,Function.update_of_ne (by omega : i ≠ a+2),Function.update_of_ne (by omega : i ≠ a+1),
        Function.update_of_ne (by omega : i ≠ a)] <;> rfl
    · rw [realAt,if_neg (by omega),show copied.rm = _ from parentReal,Function.update_of_ne (by omega : i ≠ a)]
  · rw [h19,h56]
    unfold childInputCells at reserved
    omega
  · rw [h19]
    change a ≤ a+(3+3*E)
    omega
  · change SchedulerBirthInputBlock a (a+childInputCells L E) L t.machine
    refine ⟨?_,?_,?_⟩
    · intro j lo hi
      interval_cases j <;>
        simp only [h17,h18,h19,h20,h21,h22,h23,h24,childInputCells] <;> omega
    · rw [h17,h21,h19]
      omega
    · rw [h19]
      unfold childInputCells
      omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private birthNaturalInputCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

theorem solution :
  (∀ {start labels edges reserved : ℕ}
    (room : start+childInputCells labels edges ≤ reserved),
    start+(3+3*edges) ≤ reserved ∧ start+(1+edges) ≤ reserved ∧
      (start+(3+3*edges)+4)+labels ≤ reserved) ∧
  (∀ {base endAt labels : ℕ} {s t : ArithmeticState}
    (block : SchedulerBirthInputBlock base endAt labels s)
    (registers : ∀ j, 17 ≤ j → j ≤ 24 → t.nr j = s.nr j),
    SchedulerBirthInputBlock base endAt labels t) ∧
  (∀ (pre post : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (room : s.machine.nr 58+childInputCells (s.machine.nr 10) (s.machine.nr 11) ≤ s.machine.nr 28),
    let P := pre ++ schedulerBirthCode pre.length ++ post
    let initial := {s.machine with pc := 0}
    let natural := (arithmeticStep (birthNaturalInputCode 0))^[7*initial.nr 10+21*initial.nr 11+39] initial
    let ticks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(schedulerBirthCode pre.length).length ∧ t.machine.halted = false ∧
    t.machine.nm = natural.nm ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    (∀ j, j ≠ 11 → j ≠ 12 → t.machine.nr j = natural.nr j) ∧
    (∀ i, t.machine.rm i = if s.machine.nr 58+1 ≤ i ∧ i < s.machine.nr 58+1+s.machine.nr 11 then 1 else natural.rm i) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j ≥ 64, t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j)) ∧
  (∀ (pre post : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (parents : List ℕ) (piece : Graph)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece),
    let P := pre ++ schedulerBirthCode pre.length ++ post
    let ticks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(schedulerBirthCode pre.length).length ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[]) ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 27 = s.machine.nr 27 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length piece.length ∧
    (∀ i, s.machine.nr 56 ≤ i → t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ j, j ∈ ([1,2,38,40,41,57,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j ≥ 64, t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j) ∧
    t.machine.nr 28 = s.machine.nr 28+(parents.length+piece.length)*(3*s.machine.nr 12) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    t.machine.nr 19+4+parents.length ≤ t.machine.nr 56 ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length piece.length)
      parents.length t.machine) :=
  ⟨@birthInputChecked_birth_buffer_bounds, @birthInputChecked_SchedulerBirthInputBlock_preserve, @birthInputChecked_schedulerBirthCode_loaded, @birthInputChecked_schedulerBirthCode_inputArrays⟩

#print axioms solution
