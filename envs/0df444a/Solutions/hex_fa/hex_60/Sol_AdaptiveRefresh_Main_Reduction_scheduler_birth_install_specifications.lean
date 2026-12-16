-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_birth_install_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T09:18:15.326837+00:00
-- url     : https://prove2.me/submissions/461e888e-f36e-4881-b018-af1b3ee428de

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Theorems.hex_b9.hex_8c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_directory_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open VehicleRoutingSurvey.Routing


namespace AdaptiveRefresh.Main.Reduction

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private birthAllocateSlotCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthSelectSlotCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private birthHeadSelectCode from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

private theorem birthInstallImported_pieceDirectoryCode_correct : (∀ (s : ArithmeticState) (store : Bool)
    (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep (pieceDirectoryCode store))^[4*s.nr 2+10] s
    let a := pieceDirectoryAddress s (s.nr 27)
    t.pc = 13 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 4 = a ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 8 < j → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm a (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm a)) :=
  scheduler_directory_specifications.2.2.2

private theorem birthInstallImported_ledgerRowPointer_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 2*(4*s.nr 2+6)+9
    let t := (arithmeticStep ledgerRowPointerCode)^[ticks] s
    t.pc = 27 ∧ t.halted = false ∧
      t.nr 4 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem birthInstallImported_initializeLedgerHead_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep initializeLedgerHeadCode)^[4] s
    let h := s.nr 45
    let d := s.nr 41
    t.pc = 4 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update s.nm (h+d) h) (h+d+d) h ∧
      ∀ j ≠ 46, t.nr j = s.nr j) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem birthInstallImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem birthInstallImported_relocateBranch_add : (∀ (x y : ℕ) (op : ArithmeticInstruction),
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem birthInstallChecked_birthRunBlocks (setup next tail : List ArithmeticInstruction)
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
    have linked := birthInstallImported_relocateBranch_liveRun [] setup rest s setupTicks live
    simpa only [List.length_nil,List.nil_append,relocateZero,shiftZero,f,code,rest,afterSetup,
      List.append_assoc] using linked
  change f^[nextTicks+setupTicks] s = _
  rw [Function.iterate_add_apply f nextTicks setupTicks,first]
  exact birthInstallImported_relocateBranch_liveRun setup next tail u nextTicks nextLive

private theorem birthInstallChecked_arithmeticRun_preserves_register {p : List ArithmeticInstruction}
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

private theorem birthInstallChecked_birthDirectory_relocate (base : ℕ) :
    (birthDirectoryCode 0).map (relocateBranch base) = birthDirectoryCode base := by
  have allocate : birthAllocateSlotCode.map (relocateBranch base) = birthAllocateSlotCode := rfl
  have select : birthSelectSlotCode.map (relocateBranch base) = birthSelectSlotCode := rfl
  simp only [birthDirectoryCode,List.map_append,List.map_map,Function.comp_def,Nat.zero_add,birthInstallImported_relocateBranch_add,allocate,select]


private theorem birthInstallChecked_birthDirectory_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false) :
    let t := (arithmeticStep (birthDirectoryCode 0))^[4*s.nr 2+17] s
    t.pc = (birthDirectoryCode 0).length ∧ t.halted = false ∧ t.nr 1 = s.nr 59 ∧
    t.nr 59 = s.nr 59+1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
    t.nm = Function.update s.nm (pieceContextAddress s (s.nr 27)) (s.nr 59) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, 8 < j → j ∉ ([9,26,27,59] : List ℕ) → t.nr j = s.nr j) := by
  let code := birthDirectoryCode 0
  let run := arithmeticStep code
  let regs := Function.update (Function.update (Function.update (Function.update (Function.update s.nr
    8 0) 26 (s.nr 59)) 9 1) 59 (s.nr 59+1)) 27 (2*s.nr 27)
  let u := {s with pc := 0,nr := regs}
  have allocation : (arithmeticStep birthAllocateSlotCode)^[5] s = {u with pc := 5} := by
    simp [birthAllocateSlotCode,arithmeticStep,Function.iterate_succ_apply',pc,live,u,regs,Nat.two_mul]
  have uBits : u.nr 2 = s.nr 2 := rfl
  let ticks := 4*s.nr 2+10
  let q := (arithmeticStep (pieceDirectoryCode true))^[ticks] u
  obtain ⟨position,alive,_,bits,floor,_,real,reals,keep,stores⟩ := birthInstallImported_pieceDirectoryCode_correct u true rfl live
  simp only [if_true,uBits] at position alive bits floor real reals keep stores
  have allocLive : ((arithmeticStep birthAllocateSlotCode)^[5] s).halted = false := by rw [allocation]; exact live
  have allocPc : ((arithmeticStep birthAllocateSlotCode)^[5] s).pc = birthAllocateSlotCode.length := by rw [allocation]; rfl
  have first : run^[ticks+5] s = shiftPC 5 q := by
    have steps := birthInstallChecked_birthRunBlocks birthAllocateSlotCode (pieceDirectoryCode true) birthSelectSlotCode s 5 ticks
      allocLive allocPc (by rwa [allocation])
    simpa only [allocation,run,code,birthDirectoryCode,Nat.zero_add,q,u,
      show birthAllocateSlotCode.length = 5 from rfl] using steps
  have fetch0 : code[18]? = some (.natConst 8 0) := rfl
  have fetch1 : code[19]? = some (.natAdd 1 26 8) := rfl
  have storedSlot : q.nr 26 = s.nr 59 := by
    -- The store reads register 26. Use the exact directory block's destinations.
    have none : (pieceDirectoryCode true).all (fun op => decide
        (naturalDestination op ≠ some 26 ∧ realDestination op ≠ some 26)) = true := by decide
    exact (birthInstallChecked_arithmeticRun_preserves_register (p := pieceDirectoryCode true) (s := u) (r := 26) ticks
      (fun op h => (of_decide_eq_true (List.all_eq_true.mp none op h)).1)
      (fun op h => (of_decide_eq_true (List.all_eq_true.mp none op h)).2)).1
  let v := {q with pc := 20,nr := Function.update (Function.update q.nr 8 0) 1 (s.nr 59)}
  have finish : run^[2] (shiftPC 5 q) = v := by
    simp [run,arithmeticStep,Function.iterate_succ_apply',shiftPC,show q.pc = 13 from position,
      show q.halted = false from alive,fetch0,fetch1,storedSlot,v]
  have done : run^[4*s.nr 2+17] s = v := by
    rw [show 4*s.nr 2+17 = 2+(ticks+5) by dsimp [ticks]; omega,Function.iterate_add_apply run 2,first,finish]
  dsimp only
  rw [show (arithmeticStep code)^[4*s.nr 2+17] s = _ from done]
  refine ⟨rfl,alive,rfl,?_,bits,floor,?_,real,reals,?_⟩
  · exact keep 59 (by decide) (by decide)
  · have uFloor : u.nr 56 = s.nr 56 := rfl
    have uSlot : u.nr 26 = s.nr 59 := rfl
    have uKey : u.nr 27 = 2*s.nr 27 := rfl
    change q.nm = Function.update u.nm (pieceDirectoryAddress u (u.nr 27)) (u.nr 26) at stores
    change q.nm = _
    simpa only [show u.nm = s.nm from rfl,uBits,uFloor,uSlot,uKey,pieceContextAddress,
      pieceDirectoryAddress] using stores
  · intro j above «protected»
    have safe (r : ℕ) (member : r ∈ ([9,26,27,59] : List ℕ)) : j ≠ r :=
      fun eq => «protected» (eq.symm ▸ member)
    change v.nr j = s.nr j
    simp only [v,Function.update_of_ne (by omega : j ≠ 1),Function.update_of_ne (by omega : j ≠ 8)]
    rw [show q.nr j = u.nr j from keep j above (safe 26 (by decide))]
    simp only [u,regs,Function.update_of_ne (safe 9 (by decide)),Function.update_of_ne (safe 26 (by decide)),
      Function.update_of_ne (safe 27 (by decide)),Function.update_of_ne (safe 59 (by decide)),
      Function.update_of_ne (by omega : j ≠ 8)]

private theorem birthHead_relocate_from (base offset : ℕ) :
    (birthHeadCode offset).map (relocateBranch base) = birthHeadCode (base+offset) := by
  have head : List.map (relocateBranch base) [.natConst 0 0] = [.natConst 0 0] := rfl
  have select : birthHeadSelectCode.map (relocateBranch base) = birthHeadSelectCode := rfl
  have init : initializeLedgerHeadCode.map (relocateBranch base) = initializeLedgerHeadCode := rfl
  simp only [birthHeadCode,List.map_append,head,select,init,List.map_map,
    Function.comp_def,birthInstallImported_relocateBranch_add,Nat.add_assoc]

private theorem birthInstallChecked_birthHead_relocate (base : ℕ) : (birthHeadCode 0).map (relocateBranch base) = birthHeadCode base := by
  simpa only [Nat.add_zero] using birthHead_relocate_from base 0

private theorem birthInstallChecked_birthHead_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false) :
    let t := (arithmeticStep (birthHeadCode 0))^[8*s.nr 2+28] s
    let head := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0
    let d := s.nr 41
    t.pc = (birthHeadCode 0).length ∧ t.halted = false ∧ t.nr 45 = head ∧
    t.nm = Function.update (Function.update s.nm (head+d) head) (head+d+d) head ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → j ≠ 45 → j ≠ 46 → t.nr j = s.nr j) := by
  let pre : List ArithmeticInstruction := [.natConst 0 0]
  let before := pre ++ ledgerRowPointerCode.map (relocateBranch pre.length) ++ birthHeadSelectCode
  let code := birthHeadCode 0
  let run := arithmeticStep code
  let u := {s with pc := 0,nr := Function.update s.nr 0 0}
  have headInit : (arithmeticStep pre) s = {u with pc := 1} := by simp [pre,arithmeticStep,pc,live,u]
  have headStep : ((arithmeticStep pre)^[1] s) = {u with pc := 1} := by
    simpa only [Function.iterate_one] using headInit
  have headLive : ((arithmeticStep pre)^[1] s).halted = false := by simpa [headInit] using live
  have headPc : ((arithmeticStep pre)^[1] s).pc = pre.length := by simp [pre,headInit]
  let addressTicks := 8*s.nr 2+21
  let q := (arithmeticStep ledgerRowPointerCode)^[addressTicks] u
  have pointer := birthInstallImported_ledgerRowPointer_correct u rfl live
  dsimp only at pointer
  have width : u.nr 2 = s.nr 2 := rfl
  rw [show 2*(4*u.nr 2+6)+9 = addressTicks by rw [width]; dsimp [addressTicks]; omega] at pointer
  obtain ⟨pos,alive,point,nat,real,reals,keep⟩ := pointer
  have atPointer : (arithmeticStep before)^[addressTicks+1] s = shiftPC 1 q := by
    have step := birthInstallChecked_birthRunBlocks pre ledgerRowPointerCode birthHeadSelectCode s 1 addressTicks headLive headPc
      (by simpa [headInit,u] using alive)
    simpa only [headStep,before,pre,q,u,List.length_singleton] using step
  let h := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0
  have ptr : q.nr 4 = h := point
  have prefix0 : before[28]? = some (.natConst 8 0) := rfl
  have prefix1 : before[29]? = some (.natAdd 45 4 8) := rfl
  let v := {q with pc := 30,nr := Function.update (Function.update q.nr 8 0) 45 h}
  have pick : (arithmeticStep before)^[2] (shiftPC 1 q) = v := by
    simp [arithmeticStep,Function.iterate_succ_apply',shiftPC,show q.pc = 27 from pos,
      show q.halted = false from alive,ptr,prefix0,prefix1,v]
  have prepared : (arithmeticStep before)^[8*s.nr 2+24] s = v := by
    rw [show 8*s.nr 2+24 = 2+(addressTicks+1) by dsimp [addressTicks]; omega,
      Function.iterate_add_apply (arithmeticStep before) 2,atPointer,pick]
  let localHead := {v with pc := 0}
  let t := (arithmeticStep initializeLedgerHeadCode)^[4] localHead
  have vLive : v.halted = false := alive
  have vPc : v.pc = before.length := rfl
  obtain ⟨finish,nowLive,rm,rr,links,finalKeep⟩ := birthInstallImported_initializeLedgerHead_correct localHead rfl vLive
  have linear : initializeLedgerHeadCode.map (relocateBranch before.length) = initializeLedgerHeadCode := rfl
  have after : run^[8*s.nr 2+28] s = shiftPC before.length t := by
    have steps := birthInstallChecked_birthRunBlocks before initializeLedgerHeadCode [] s (8*s.nr 2+24) 4
      (prepared.symm ▸ vLive) (prepared.symm ▸ vPc) (by rwa [prepared])
    change (arithmeticStep (before ++ initializeLedgerHeadCode.map (relocateBranch before.length) ++ []))^[
      4+(8*s.nr 2+24)] s = shiftPC before.length
        ((arithmeticStep initializeLedgerHeadCode)^[4]
          {(arithmeticStep before)^[8*s.nr 2+24] s with pc := 0}) at steps
    rw [prepared,linear,List.append_nil,show 4+(8*s.nr 2+24) = 8*s.nr 2+28 by omega] at steps
    exact steps
  dsimp only
  rw [show (arithmeticStep code)^[8*s.nr 2+28] s = _ from after]
  have ctl (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 8 < j) (notHead : j ≠ 45) : localHead.nr j = s.nr j := by
    have was : q.nr j = u.nr j := keep j safe
    simp only [localHead,v,Function.update_of_ne notHead,Function.update_of_ne (by omega : j ≠ 8),was,
      u,Function.update_of_ne (by omega : j ≠ 0)]
  refine ⟨congrArg (before.length+·) finish,nowLive,?_,?_,rm.trans real,rr.trans reals,?_⟩
  · exact finalKeep 45 (by decide)
  · change t.nm = _
    rw [links,show localHead.nr 45 = h from rfl,ctl 41 (by decide) (by decide),show localHead.nm = s.nm from nat]
  · intro j safe h45 h46
    exact (finalKeep j h46).trans (ctl j safe h45)

private theorem birthInstallChecked_birthInstall_relocate (base : ℕ) : (birthInstallCode 0).map (relocateBranch base) = birthInstallCode base := by
  have length : (birthDirectoryCode 0).length = (birthDirectoryCode base).length := by
    rw [← birthInstallChecked_birthDirectory_relocate base,List.length_map]
  simp only [birthInstallCode,List.map_append,birthInstallChecked_birthDirectory_relocate,birthHead_relocate_from,Nat.zero_add,length]

private theorem birthInstallChecked_birthInstall_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false) :
    let t := (arithmeticStep (birthInstallCode 0))^[12*s.nr 2+45] s
    let slot := s.nr 59
    let head := ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0
    let d := s.nr 41
    let registered := Function.update s.nm (pieceContextAddress s (s.nr 27)) slot
    t.pc = (birthInstallCode 0).length ∧ t.halted = false ∧ t.nr 1 = slot ∧ t.nr 59 = slot+1 ∧ t.nr 45 = head ∧
    t.nm = Function.update (Function.update registered (head+d) head) (head+d+d) head ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 2 ∨ 8 < j → j ∉ ([9,26,27,45,46,59] : List ℕ) → t.nr j = s.nr j) := by
  let before := birthDirectoryCode 0
  let directory := (arithmeticStep before)^[4*s.nr 2+17] s
  let u := {directory with pc := 0}
  let q := (arithmeticStep (birthHeadCode 0))^[8*s.nr 2+28] u
  obtain ⟨arrived,alive,selected,next,bits,floor,registered,real,reals,keep⟩ := birthInstallChecked_birthDirectory_correct s pc live
  have uBits : u.nr 2 = s.nr 2 := bits
  have uFloor : u.nr 56 = s.nr 56 := floor
  have uSlot : u.nr 1 = s.nr 59 := selected
  have uStride : u.nr 41 = s.nr 41 := keep 41 (by decide) (by decide)
  have headRun := birthInstallChecked_birthHead_correct u rfl alive
  dsimp only at headRun
  rw [uBits,uFloor,uSlot,uStride] at headRun
  obtain ⟨exit,stillLive,head,written,outReal,outRegs,headKeep⟩ := headRun
  have done : (arithmeticStep (birthInstallCode 0))^[12*s.nr 2+45] s = shiftPC before.length q := by
    have steps := birthInstallChecked_birthRunBlocks before (birthHeadCode 0) [] s (4*s.nr 2+17) (8*s.nr 2+28) alive arrived stillLive
    simpa only [birthInstallCode, before,birthInstallChecked_birthHead_relocate,Nat.zero_add,List.append_nil,q,
      show (8*s.nr 2+28)+(4*s.nr 2+17) = 12*s.nr 2+45 by omega] using steps
  dsimp only
  rw [done]
  refine ⟨?_,stillLive,(headKeep 1 (by decide) (by decide) (by decide)).trans uSlot,
    (headKeep 59 (by decide) (by decide) (by decide)).trans next,head,?_,outReal.trans real,outRegs.trans reals,?_⟩
  · have size : (birthHeadCode before.length).length = (birthHeadCode 0).length := by
      rw [← birthInstallChecked_birthHead_relocate before.length,List.length_map]
    change before.length+q.pc = _
    rw [show q.pc = _ from exit,show (birthInstallCode 0).length = before.length+(birthHeadCode before.length).length by
      simp only [birthInstallCode,before,Nat.zero_add,List.length_append],size]
  · change q.nm = _
    rw [show q.nm = _ from written,show u.nm = _ from registered]
  · intro j high «protected»
    have safe (k : ℕ) (member : k ∈ ([9,26,27,45,46,59] : List ℕ)) : j ≠ k := by
      intro eq
      exact «protected» (eq.symm ▸ member)
    have first : u.nr j = s.nr j := by
      rcases high with rfl|high
      · exact uBits
      · exact keep j high (by
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
          exact ⟨safe 9 (by decide),safe 26 (by decide),safe 27 (by decide),safe 59 (by decide)⟩)
    exact (headKeep j (by omega) (safe 45 (by decide)) (safe 46 (by decide))).trans first

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

theorem solution :
  (∀ {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r),
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r) ∧
  (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) ∧
  (∀ (base : ℕ),
    (birthDirectoryCode 0).map (relocateBranch base) = birthDirectoryCode base) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep (birthDirectoryCode 0))^[4*s.nr 2+17] s
    t.pc = (birthDirectoryCode 0).length ∧ t.halted = false ∧ t.nr 1 = s.nr 59 ∧
    t.nr 59 = s.nr 59+1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
    t.nm = Function.update s.nm (pieceContextAddress s (s.nr 27)) (s.nr 59) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, 8 < j → j ∉ ([9,26,27,59] : List ℕ) → t.nr j = s.nr j)) ∧
  (∀ (base : ℕ),
    (birthHeadCode 0).map (relocateBranch base) = birthHeadCode base) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep (birthHeadCode 0))^[8*s.nr 2+28] s
    let head := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0
    let d := s.nr 41
    t.pc = (birthHeadCode 0).length ∧ t.halted = false ∧ t.nr 45 = head ∧
    t.nm = Function.update (Function.update s.nm (head+d) head) (head+d+d) head ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → j ≠ 45 → j ≠ 46 → t.nr j = s.nr j)) ∧
  (∀ (base : ℕ),
    (birthInstallCode 0).map (relocateBranch base) = birthInstallCode base) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep (birthInstallCode 0))^[12*s.nr 2+45] s
    let slot := s.nr 59
    let head := ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0
    let d := s.nr 41
    let registered := Function.update s.nm (pieceContextAddress s (s.nr 27)) slot
    t.pc = (birthInstallCode 0).length ∧ t.halted = false ∧ t.nr 1 = slot ∧ t.nr 59 = slot+1 ∧ t.nr 45 = head ∧
    t.nm = Function.update (Function.update registered (head+d) head) (head+d+d) head ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 2 ∨ 8 < j → j ∉ ([9,26,27,45,46,59] : List ℕ) → t.nr j = s.nr j)) :=
  ⟨@birthInstallChecked_arithmeticRun_preserves_register, @birthInstallChecked_birthRunBlocks, @birthInstallChecked_birthDirectory_relocate, @birthInstallChecked_birthDirectory_correct, @birthInstallChecked_birthHead_relocate, @birthInstallChecked_birthHead_correct, @birthInstallChecked_birthInstall_relocate, @birthInstallChecked_birthInstall_correct⟩

#print axioms solution
