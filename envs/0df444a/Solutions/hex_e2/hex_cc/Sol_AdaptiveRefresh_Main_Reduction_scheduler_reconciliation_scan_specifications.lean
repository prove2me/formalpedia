-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_reconciliation_scan_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T00:32:25.670527+00:00
-- url     : https://prove2.me/submissions/90bf7cb0-c7d9-4682-9119-19a06ceaeec2

import Definitions.hex_43.hex_6b.Def_AdaptiveRefresh_Main_Reduction_SchedulerReconciliationScan
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_d3.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_metadata_specifications
import Theorems.hex_74.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_store_log_specifications
import Theorems.hex_6c.hex_ac.Thm_AdaptiveRefresh_Main_Reduction_scheduler_indexed_reconciliation_specifications

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open VehicleRoutingSurvey.Routing
open private smallDivisor from Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
open private relocateKernel readIndexedRow reconcileRowInit reconcileRowSelect reconcileRowPointer readReconcileHead from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

private theorem ledgerRowPointer_length : ledgerRowPointerCode.length = 27 := rfl

private theorem scanImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem scanImported_relocateBranch_add : (∀ (x y : ℕ) (op : ArithmeticInstruction),
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem scanImported_ledgerRowPointer_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 2*(4*s.nr 2+6)+9
    let t := (arithmeticStep ledgerRowPointerCode)^[ticks] s
    t.pc = 27 ∧ t.halted = false ∧
      t.nr 4 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) (s.nr 0) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem scanImported_schedulerQuotientCode_length : (∀ (three : Bool),
    (schedulerQuotientCode three).length = 14) :=
  scheduler_child_metadata_specifications.2.2.2.2.1

private theorem scanImported_schedulerQuotient_from_zero : (∀ (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (left : s.nr 32 = bits) (hz : s.nr 8 = 0)
    (ho : s.nr 9 = 1) (zero : s.nr 33 = 0) (size : s.nr 31 < smallDivisor three * 2^bits),
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (schedulerQuotientCode three))^[ticks] s
      t.pc = 14 ∧ t.halted = false ∧ t.nr 33 = s.nr 31/smallDivisor three ∧
        t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
        (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j)) :=
  scheduler_child_metadata_specifications.2.2.2.2.2.2.2.1

private theorem scanImported_schedulerQuotient_word_bound : (∀ (three : Bool) {bits height word : ℕ}
    (fits : height ≤ 2^bits) (kept : word ≤ 6*height),
    word < smallDivisor three * 2^(bits+4)) :=
  scheduler_child_metadata_specifications.2.2.2.2.2.2.2.2

private theorem scanImported_ledgerLogAddress_add : (∀ (b offset first count : ℕ),
    ledgerLogAddress b offset (first+count) = ledgerLogAddress b offset first+count*(8*2^b)) :=
  scheduler_store_log_specifications.2.2.2.2.2.1

private theorem scanImported_schedulerChildHeight_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (pc : ℕ),
    let t := (arithmeticStep (schedulerChildHeightCode 0))^[4*s.nr 2+9] s
    t.pc = 12 ∧ t.halted = false ∧
      t.nr 36 = (readOutput (activeChildState s pc)).length ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 6 < j) → j ≠ 36 → t.nr j = s.nr j)) :=
  scheduler_indexed_reconciliation_specifications.1

private theorem scanImported_reconcileIndexedRow_length : (∀ (base next : ℕ),
    (reconcileIndexedRowCode base next).length = 213) :=
  scheduler_indexed_reconciliation_specifications.2.2.2.2.2.1

private theorem scanImported_schedulerReconcileCode_length : (∀ (base dispatch : ℕ),
    (schedulerReconcileCode base dispatch).length = 330) :=
  scheduler_indexed_reconciliation_specifications.2.2.2.2.2.2.2.2.2

private theorem reconcile_fetch (pre post : List ArithmeticInstruction) (dispatch : ℕ) {i : ℕ}
    (hi : i < 330) :
    (pre ++ schedulerReconcileCode pre.length dispatch ++ post)[pre.length+i]? =
      (schedulerReconcileCode pre.length dispatch)[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa [scanImported_schedulerReconcileCode_length] using hi)]

private theorem reconcile_setup_length (base : ℕ) :
    (schedulerChildHeightCode base ++ readReconcileHead (base+12)).length = 42 := by
  simp [schedulerChildHeightCode,readReconcileHead,relocateKernel,contextAddressCode,ledgerRowPointer_length]

private theorem reconcile_height_length (base : ℕ) : (schedulerChildHeightCode base).length = 12 := by
  simp [schedulerChildHeightCode,relocateKernel,contextAddressCode]

private theorem reconcile_head_length (base : ℕ) : (readReconcileHead base).length = 30 := by
  simp [readReconcileHead,relocateKernel,ledgerRowPointer_length]

theorem schedulerReconcile_setup (pre post : List ArithmeticInstruction) (dispatch childPC : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length) (live : s.halted = false) :
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let t := f^[12*s.nr 2+33] s
    t.pc = pre.length+42 ∧ t.halted = false ∧
    t.nr 36 = (readOutput (activeChildState s childPC)).length ∧
    t.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0 ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 36 → j ≠ 45 → t.nr j = s.nr j) := by
  let block := schedulerReconcileCode pre.length dispatch
  let f := arithmeticStep (pre ++ block ++ post)
  let height := {s with pc := 0}
  let ht := 4*s.nr 2+9
  let v := (arithmeticStep (schedulerChildHeightCode 0))^[ht] height
  obtain ⟨atHeight,liveHeight,heightValue,heightNat,heightReal,heightRegs,heightKeep⟩ :=
    scanImported_schedulerChildHeight_correct height rfl live childPC
  have relocate : (schedulerChildHeightCode 0).map (relocateBranch pre.length) =
      schedulerChildHeightCode pre.length := by
    simp only [schedulerChildHeightCode,relocateKernel,List.map_append,List.map_map,Function.comp_def,
      scanImported_relocateBranch_add,List.map_cons,List.map_nil,Nat.zero_add]
    simp only [relocateBranch]
    rfl
  have heightPlacement : block = schedulerChildHeightCode pre.length ++ block.drop 12 := rfl
  have entered : shiftPC pre.length height = s := by
    cases s
    simp_all [shiftPC,height]
  have measured := scanImported_relocateBranch_liveRun pre (schedulerChildHeightCode 0) (block.drop 12++post) height ht liveHeight
  have joined : pre ++ schedulerChildHeightCode pre.length ++ (block.drop 12++post) = pre ++ block ++ post := by
    conv_rhs => rw [heightPlacement]
    simp only [List.append_assoc]
  rw [entered,relocate,joined] at measured
  let base := pre.length
  let q := {v with pc := 0,nr := Function.update v.nr 0 0}
  let pointer := pre ++ block.take 13
  have len : pointer.length = base+13 := by simp [pointer,block,scanImported_schedulerReconcileCode_length,base]
  have setZero : f (shiftPC base v) = shiftPC pointer.length q := by
    have fetch : (pre ++ block ++ post)[base+12]? = some (.natConst 0 0) :=
      by
        rw [reconcile_fetch pre post dispatch (i := 12) (by decide)]
        simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
          List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
          reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
    have position : (shiftPC base v).pc = base+12 := congrArg (base+·) atHeight
    have liveV : (shiftPC base v).halted = false := liveHeight
    have fetchedAt : (pre ++ block ++ post)[(shiftPC base v).pc]? = some (.natConst 0 0) := position.symm ▸ fetch
    change arithmeticStep (pre ++ block ++ post) (shiftPC base v) = shiftPC pointer.length q
    rw [arithmeticStep,if_neg (by simp [liveV]),fetchedAt]
    have atEnd : v.pc = 12 := atHeight
    simp [shiftPC,len,q,atEnd,Nat.add_assoc]
  let ticks := 8*s.nr 2+21
  let r := (arithmeticStep ledgerRowPointerCode)^[ticks] q
  have bits : q.nr 2 = s.nr 2 := heightKeep 2 (by decide) (by decide)
  have placed : pre ++ block ++ post =
      pointer ++ ledgerRowPointerCode.map (relocateBranch pointer.length) ++ (block.drop 40++post) := by
    rw [len]
    simp only [pointer,List.append_assoc]
    rfl
  have pointed := scanImported_ledgerRowPointer_correct q rfl liveHeight
  dsimp only at pointed
  rw [bits,show 2*(4*s.nr 2+6)+9 = ticks by dsimp [ticks]; omega] at pointed
  obtain ⟨rAt,rLive,rAddress,rNat,rReal,rRegs,rKeep⟩ := pointed
  have addressed := scanImported_relocateBranch_liveRun pointer ledgerRowPointerCode (block.drop 40++post) q ticks rLive
  rw [← placed] at addressed
  let sink := ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0
  have address : r.nr 4 = sink := by
    rw [show r.nr 4 = _ from rAddress]
    have widthEnd : v.nr 56 = s.nr 56 := heightKeep 56 (by decide) (by decide)
    have slotEnd : v.nr 1 = s.nr 1 := heightKeep 1 (by decide) (by decide)
    simp [q,sink,bits,widthEnd,slotEnd]
  let t := {r with pc := base+42,nr := Function.update (Function.update r.nr 8 0) 45 sink}
  have setters : f^[2] (shiftPC pointer.length r) = t := by
    have a : (pre ++ block ++ post)[base+40]? = some (.natConst 8 0) :=
      by
        rw [reconcile_fetch pre post dispatch (i := 40) (by decide)]
        simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
          List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
          reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
    have b : (pre ++ block ++ post)[base+41]? = some (.natAdd 45 4 8) :=
      by
        rw [reconcile_fetch pre post dispatch (i := 41) (by decide)]
        simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
          List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
          reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
          Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
    change (arithmeticStep (pre ++ block ++ post))^[2] (shiftPC pointer.length r) = t
    generalize pre ++ block ++ post = words at a b ⊢
    have alive : r.halted = false := rLive
    simp [t,Function.iterate_succ_apply',arithmeticStep,shiftPC,len,show r.pc = 27 from rAt,alive,a,b,address,
      Nat.add_assoc]
  dsimp only
  change let result := f^[12*s.nr 2+33] s; _
  dsimp only
  rw [show 12*s.nr 2+33 = 2+(ticks+(1+ht)) by dsimp [ticks,ht]; omega,
    Function.iterate_add_apply f 2,Function.iterate_add_apply f ticks,Function.iterate_add_apply f 1,
    Function.iterate_one,show f^[ht] s = shiftPC base v from measured,
    setZero,show f^[ticks] (shiftPC pointer.length q) = shiftPC pointer.length r from addressed,setters]
  refine ⟨rfl,rLive,?_,by simp only [t,Function.update_self,sink],
    rNat.trans heightNat,rReal.trans heightReal,rRegs.trans heightRegs,?_⟩
  · have graph : activeChildState height childPC = activeChildState s childPC := by cases s; rfl
    change (Function.update (Function.update r.nr 8 0) 45 sink) 36 = _
    rw [Function.update_of_ne (by decide : 36 ≠ 45),Function.update_of_ne (by decide : 36 ≠ 8)]
    exact (rKeep 36 (by decide)).trans (heightValue.trans (congrArg (List.length ∘ readOutput) graph))
  · intro j safe ne36 ne45
    have ne8 : j ≠ 8 := by omega
    have ne0 : j ≠ 0 := by omega
    have before : v.nr j = s.nr j := heightKeep j (by omega) ne36
    have fromHead : q.nr j = s.nr j := by
      change Function.update v.nr 0 0 j = s.nr j
      rw [Function.update_of_ne ne0,before]
    change Function.update (Function.update r.nr 8 0) 45 sink j = s.nr j
    rw [Function.update_of_ne ne45,Function.update_of_ne ne8]
    exact (rKeep j safe).trans fromHead

theorem schedulerReconcile_begin (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+42) (live : s.halted = false) :
    let ticks := if s.nr 36 ≤ s.nr 37 then 7 else 6
    let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
    t = {s with
      pc := pre.length+51
      nr := Function.update (Function.update (Function.update (Function.update (Function.update
        s.nr 8 0) 51 0) 35 (s.nr 38)) 52 (min (s.nr 36) (s.nr 37))) 39 (max (s.nr 36) (s.nr 37))} := by
  let code := pre ++ schedulerReconcileCode pre.length dispatch ++ post
  let b := pre.length
  have g42 : code[b+42]? = some (.natConst 8 0) := by
    rw [reconcile_fetch pre post dispatch (i := 42) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g43 : code[b+43]? = some (.natConst 51 0) := by
    rw [reconcile_fetch pre post dispatch (i := 43) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g44 : code[b+44]? = some (.natAdd 35 38 8) := by
    rw [reconcile_fetch pre post dispatch (i := 44) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g45 : code[b+45]? = some (.natBranch 36 37 (b+46) (b+49)) := by
    rw [reconcile_fetch pre post dispatch (i := 45) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g46 : code[b+46]? = some (.natAdd 52 36 8) := by
    rw [reconcile_fetch pre post dispatch (i := 46) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g47 : code[b+47]? = some (.natAdd 39 37 8) := by
    rw [reconcile_fetch pre post dispatch (i := 47) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g48 : code[b+48]? = some (.jump (b+51)) := by
    rw [reconcile_fetch pre post dispatch (i := 48) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g49 : code[b+49]? = some (.natAdd 52 37 8) := by
    rw [reconcile_fetch pre post dispatch (i := 49) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g50 : code[b+50]? = some (.natAdd 39 36 8) := by
    rw [reconcile_fetch pre post dispatch (i := 50) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  change (arithmeticStep code)^[if s.nr 36 ≤ s.nr 37 then 7 else 6] s = _
  generalize code = words at g42 g43 g44 g45 g46 g47 g48 g49 g50 ⊢
  by_cases h : s.nr 36 ≤ s.nr 37
  · simp [b,arithmeticStep,Function.iterate_succ_apply',pc,live,h,min_eq_left h,max_eq_right h,
      g42,g43,g44,g45,g46,g47,g48,Nat.add_assoc]
  · have r : s.nr 37 ≤ s.nr 36 := by omega
    simp [b,arithmeticStep,Function.iterate_succ_apply',pc,live,h,min_eq_right r,max_eq_left r,
      g42,g43,g44,g45,g49,g50,Nat.add_assoc]

theorem schedulerReconcile_boundary (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+51) (live : s.halted = false) (zero : s.nr 8 = 0) :
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    if s.nr 39 ≤ s.nr 52 then f s = {s with pc := pre.length+54}
    else f^[3] s = {s with pc := pre.length+108,nr := Function.update s.nr 34 (s.nr 52)} := by
  let code := pre ++ schedulerReconcileCode pre.length dispatch ++ post
  have a : code[pre.length+51]? = some (.natBranch 39 52 (pre.length+54) (pre.length+52)) :=
    by
      rw [reconcile_fetch pre post dispatch (i := 51) (by decide)]
      simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
        List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
        reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have b : code[pre.length+52]? = some (.natAdd 34 52 8) := by
    rw [reconcile_fetch pre post dispatch (i := 52) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have c : code[pre.length+53]? = some (.jump (pre.length+108)) := by
    rw [reconcile_fetch pre post dispatch (i := 53) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  dsimp only
  change if s.nr 39 ≤ s.nr 52 then arithmeticStep code s = _ else (arithmeticStep code)^[3] s = _
  generalize code = words at a b c ⊢
  by_cases finished : s.nr 39 ≤ s.nr 52 <;>
    simp [arithmeticStep,Function.iterate_succ_apply',pc,live,zero,finished,a,b,c,Nat.add_assoc]

theorem schedulerReconcile_continue (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+321) (live : s.halted = false) :
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let zero := Function.update s.nr 8 0
    if s.nr 51 = 0 then f^[5] s =
        {s with pc := pre.length+51,nr := Function.update (Function.update zero 9 1) 52 (s.nr 52+1)}
    else f^[2] s = {s with pc := pre.length+54,nr := zero} := by
  let code := pre ++ schedulerReconcileCode pre.length dispatch ++ post
  have a : code[pre.length+321]? = some (.natConst 8 0) := by
    rw [reconcile_fetch pre post dispatch (i := 321) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have b : code[pre.length+322]? = some (.natBranch 51 8 (pre.length+323) (pre.length+54)) :=
    by
      rw [reconcile_fetch pre post dispatch (i := 322) (by decide)]
      simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
        List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
        reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have c : code[pre.length+323]? = some (.natConst 9 1) := by
    rw [reconcile_fetch pre post dispatch (i := 323) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have d : code[pre.length+324]? = some (.natAdd 52 52 9) := by
    rw [reconcile_fetch pre post dispatch (i := 324) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have e : code[pre.length+325]? = some (.jump (pre.length+51)) := by
    rw [reconcile_fetch pre post dispatch (i := 325) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  dsimp only
  change if s.nr 51 = 0 then (arithmeticStep code)^[5] s = _ else (arithmeticStep code)^[2] s = _
  generalize code = words at a b c d e ⊢
  by_cases log : s.nr 51 = 0 <;>
    simp [arithmeticStep,Function.iterate_succ_apply',pc,live,log,a,b,c,d,e,Nat.add_assoc]

theorem schedulerReconcile_finish (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false) (finished : s.nr 40 ≤ s.nr 35) :
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[5] s =
      {s with pc := dispatch,nr := Function.update (Function.update (Function.update s.nr 8 0) 12 (s.nr 61)) 1 1} := by
  let code := pre ++ schedulerReconcileCode pre.length dispatch ++ post
  have a : code[pre.length+54]? = some (.natBranch 40 35 (pre.length+326) (pre.length+55)) :=
    by
      rw [reconcile_fetch pre post dispatch (i := 54) (by decide)]
      simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
        List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
        reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have b : code[pre.length+326]? = some (.natConst 8 0) := by
    rw [reconcile_fetch pre post dispatch (i := 326) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have c : code[pre.length+327]? = some (.natAdd 12 61 8) := by
    rw [reconcile_fetch pre post dispatch (i := 327) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have d : code[pre.length+328]? = some (.natConst 1 1) := by
    rw [reconcile_fetch pre post dispatch (i := 328) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have e : code[pre.length+329]? = some (.jump dispatch) := by
    rw [reconcile_fetch pre post dispatch (i := 329) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  change (arithmeticStep code)^[5] s = _
  generalize code = words at a b c d e ⊢
  simp [arithmeticStep,Function.iterate_succ_apply',pc,live,finished,a,b,c,d,e,Nat.add_assoc]

/-- Advance the write-log cursor once. For a word within the output
address range, initialize the divide-by-two kernel at its placed entry. -/
theorem schedulerReconcile_logHead (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false)
    (more : s.nr 35 < s.nr 40) :
    let word := s.nm (s.nr 35)
    let fits := word ≤ 6*s.nr 39
    let nr := Function.update (Function.update (Function.update s.nr 31 word) 35 (s.nr 35+s.nr 41)) 0 (6*s.nr 39)
    let prepare := Function.update (Function.update (Function.update (Function.update nr 9 1) 0 4) 32 (s.nr 2+4)) 33 0
    let ticks := if fits then 11 else 7
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s =
      {s with pc := if fits then pre.length+65 else pre.length+54,nr := if fits then prepare else nr} := by
  let code := pre ++ schedulerReconcileCode pre.length dispatch ++ post
  let b := pre.length
  have g54 : code[b+54]? = some (.natBranch 40 35 (b+326) (b+55)) := by
    rw [reconcile_fetch pre post dispatch (i := 54) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g55 : code[b+55]? = some (.natLoad 31 35) := by
    rw [reconcile_fetch pre post dispatch (i := 55) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g56 : code[b+56]? = some (.natAdd 35 35 41) := by
    rw [reconcile_fetch pre post dispatch (i := 56) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g57 : code[b+57]? = some (.natAdd 0 39 39) := by
    rw [reconcile_fetch pre post dispatch (i := 57) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g58 : code[b+58]? = some (.natAdd 0 0 39) := by
    rw [reconcile_fetch pre post dispatch (i := 58) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g59 : code[b+59]? = some (.natAdd 0 0 0) := by
    rw [reconcile_fetch pre post dispatch (i := 59) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g60 : code[b+60]? = some (.natBranch 31 0 (b+61) (b+54)) := by
    rw [reconcile_fetch pre post dispatch (i := 60) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g61 : code[b+61]? = some (.natConst 9 1) := by
    rw [reconcile_fetch pre post dispatch (i := 61) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g62 : code[b+62]? = some (.natConst 0 4) := by
    rw [reconcile_fetch pre post dispatch (i := 62) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g63 : code[b+63]? = some (.natAdd 32 2 0) := by
    rw [reconcile_fetch pre post dispatch (i := 63) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g64 : code[b+64]? = some (.natConst 33 0) := by
    rw [reconcile_fetch pre post dispatch (i := 64) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have sum : s.nr 39+(s.nr 39+(s.nr 39+(s.nr 39+(s.nr 39+s.nr 39)))) = 6*s.nr 39 := by omega
  have active : ¬ s.nr 40 ≤ s.nr 35 := by omega
  dsimp only
  change (arithmeticStep code)^[if s.nm (s.nr 35) ≤ 6*s.nr 39 then 11 else 7] s = _
  generalize code = words at g54 g55 g56 g57 g58 g59 g60 g61 g62 g63 g64 ⊢
  by_cases h : s.nm (s.nr 35) ≤ 6*s.nr 39 <;>
    simp [b,arithmeticStep,Function.iterate_succ_apply',pc,live,active,h,sum,
      g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,Nat.add_assoc] <;>
    (funext j; simp [Function.update_apply]; split_ifs <;> omega)


/-- Both divides run with the same register contract and leave the log
cursor, height, and row-replacement tables untouched. -/
theorem schedulerReconcile_quotient (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (pc : s.pc = pre.length+(if three then 88 else 65)) (live : s.halted = false)
    (left : s.nr 32 = bits) (zero : s.nr 8 = 0) (one : s.nr 9 = 1) (initial : s.nr 33 = 0)
    (bound : s.nr 31 < smallDivisor three * 2^bits) :
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      t.pc = pre.length+(if three then 102 else 79) ∧ t.halted = false ∧
      t.nr 33 = s.nr 31/smallDivisor three ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j) := by
  let u := {s with pc := 0}
  let start := if three then 88 else 65
  let block := schedulerReconcileCode pre.length dispatch
  let leading := pre ++ block.take start
  let trailing := block.drop (start+14) ++ post
  have len : leading.length = pre.length+start := by
    have hi : start ≤ block.length := by cases three <;> simp [start,block,scanImported_schedulerReconcileCode_length]
    simp [leading,Nat.min_eq_left hi]
  have shape : pre ++ block ++ post =
      leading ++ (schedulerQuotientCode three).map (relocateBranch leading.length) ++ trailing := by
    have middle : (block.drop start).take 14 =
        (schedulerQuotientCode three).map (relocateBranch leading.length) := by
      rw [len]
      cases three <;> rfl
    have split : block = block.take start ++ ((block.drop start).take 14 ++ block.drop (start+14)) := by
      rw [← List.drop_drop, List.take_append_drop,List.take_append_drop]
    conv_lhs => rw [split]
    simp only [leading,trailing,middle,List.append_assoc]
  obtain ⟨ticks,cost,target,alive,value,nat,real,reals,keep⟩ :=
    scanImported_schedulerQuotient_from_zero three u bits rfl live left zero one initial bound
  have entered : shiftPC leading.length u = s := by
    rw [len,← pc]
    cases s
    rfl
  have run := scanImported_relocateBranch_liveRun leading (schedulerQuotientCode three) trailing u ticks alive
  rw [← shape,entered] at run
  refine ⟨ticks,cost,?_⟩
  dsimp only
  rw [show (arithmeticStep (pre ++ block ++ post))^[ticks] s = _ from run]
  refine ⟨?_,alive,value,nat,real,reals,keep⟩
  change leading.length+((arithmeticStep (schedulerQuotientCode three))^[ticks] u).pc = _
  rw [len,target]
  cases three <;> simp [start,Nat.add_assoc]

theorem schedulerReconcile_logBank (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+79) (live : s.halted = false) (zero : s.nr 8 = 0) :
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let half := s.nr 33
    let regs := Function.update s.nr 0 (2*half)
    if s.nr 31 ≤ 2*half then
      if half = 0 then f^[3] s = {s with pc := pre.length+54,nr := regs}
      else f^[9] s = {s with
        pc := pre.length+88
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          regs 9 1) 31 (half-1)) 0 4) 32 (s.nr 2+4)) 33 0}
    else f^[2] s = {s with pc := pre.length+105,nr := regs} := by
  let code := pre ++ schedulerReconcileCode pre.length dispatch ++ post
  let b := pre.length
  have g79 : code[b+79]? = some (.natAdd 0 33 33) := by
    rw [reconcile_fetch pre post dispatch (i := 79) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g80 : code[b+80]? = some (.natBranch 31 0 (b+81) (b+105)) := by
    rw [reconcile_fetch pre post dispatch (i := 80) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g81 : code[b+81]? = some (.natBranch 33 8 (b+54) (b+82)) := by
    rw [reconcile_fetch pre post dispatch (i := 81) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g82 : code[b+82]? = some (.natConst 9 1) := by
    rw [reconcile_fetch pre post dispatch (i := 82) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g83 : code[b+83]? = some (.natSub 31 33 9) := by
    rw [reconcile_fetch pre post dispatch (i := 83) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g84 : code[b+84]? = some (.natConst 0 4) := by
    rw [reconcile_fetch pre post dispatch (i := 84) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g85 : code[b+85]? = some (.natAdd 32 2 0) := by
    rw [reconcile_fetch pre post dispatch (i := 85) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g86 : code[b+86]? = some (.natConst 33 0) := by
    rw [reconcile_fetch pre post dispatch (i := 86) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g87 : code[b+87]? = some (.jump (b+88)) := by
    rw [reconcile_fetch pre post dispatch (i := 87) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  dsimp only
  change if s.nr 31 ≤ 2*s.nr 33 then (if s.nr 33 = 0 then (arithmeticStep code)^[3] s = _
      else (arithmeticStep code)^[9] s = _) else (arithmeticStep code)^[2] s = _
  generalize code = words at g79 g80 g81 g82 g83 g84 g85 g86 g87 ⊢
  by_cases parity : s.nr 31 ≤ 2*s.nr 33
  · by_cases header : s.nr 33 = 0
    · have empty : s.nr 31 = 0 := by omega
      simp [b,arithmeticStep,Function.iterate_succ_apply',pc,live,zero,header,empty,
        g79,g80,g81,Nat.add_assoc]
    · have paired : s.nr 31 ≤ s.nr 33+s.nr 33 := by omega
      simp [b,arithmeticStep,Function.iterate_succ_apply',pc,live,zero,parity,paired,header,
        g79,g80,g81,g82,g83,g84,g85,g86,g87,Nat.add_assoc,Nat.two_mul]
  · have unpaired : ¬s.nr 31 ≤ s.nr 33+s.nr 33 := by omega
    simp [b,arithmeticStep,Function.iterate_succ_apply',pc,live,parity,unpaired,g79,g80,Nat.two_mul]

theorem schedulerReconcile_logIndex (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (realBank : Bool) (pc : s.pc = pre.length+(if realBank then 105 else 102))
    (live : s.halted = false) (zero : s.nr 8 = 0) :
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[3] s =
      {s with
        pc := if s.nr 39 ≤ s.nr 33 then pre.length+54 else pre.length+108
        nr := Function.update (Function.update s.nr 51 1) 34 (s.nr 33)} := by
  let code := pre ++ schedulerReconcileCode pre.length dispatch ++ post
  let b := pre.length
  have g102 : code[b+102]? = some (.natConst 51 1) := by
    rw [reconcile_fetch pre post dispatch (i := 102) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g103 : code[b+103]? = some (.natAdd 34 33 8) := by
    rw [reconcile_fetch pre post dispatch (i := 103) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g104 : code[b+104]? = some (.natBranch 39 34 (b+54) (b+108)) := by
    rw [reconcile_fetch pre post dispatch (i := 104) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g105 : code[b+105]? = some (.natConst 51 1) := by
    rw [reconcile_fetch pre post dispatch (i := 105) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g106 : code[b+106]? = some (.natAdd 34 33 8) := by
    rw [reconcile_fetch pre post dispatch (i := 106) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  have g107 : code[b+107]? = some (.natBranch 39 34 (b+54) (b+108)) := by
    rw [reconcile_fetch pre post dispatch (i := 107) (by decide)]
    simp only [schedulerReconcileCode, reconcile_setup_length, scanImported_reconcileIndexedRow_length,
      List.getElem?_append, List.length_append, List.length_cons, List.length_nil, reconcile_height_length,
      reconcile_head_length, relocateKernel, List.length_map, scanImported_schedulerQuotientCode_length,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false] <;> rfl
  change (arithmeticStep code)^[3] s = _
  generalize code = words at g102 g103 g104 g105 g106 g107 ⊢
  cases realBank <;> simp_all [b,arithmeticStep,Function.iterate_succ_apply',Nat.add_assoc]

theorem schedulerReconcile_logStep (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false)
    (more : s.nr 35 < s.nr 40) (zero : s.nr 8 = 0) (height : s.nr 39 ≤ 2^s.nr 2) :
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let decoded := reconcileLogRow (s.nr 39) (s.nm (s.nr 35))
    let bound := 1+(s.nr 2+4)*(11+4*(s.nr 2+4))
    ∃ ticks ≤ 23+2*bound,
      let t := f^[ticks] s
      t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 35 = s.nr 35+s.nr 41 ∧
      (∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → t.nr j = s.nr j) ∧
      match decoded with
      | none => t.pc = pre.length+54
      | some i => t.pc = pre.length+108 ∧ t.nr 34 = i ∧ t.nr 51 = 1 := by
  let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
  let word := s.nm (s.nr 35)
  let bits := s.nr 2+4
  let bound := 1+bits*(11+4*bits)
  let preserve (q : ArithmeticState) :=
    q.halted = false ∧ q.nm = s.nm ∧ q.rm = s.rm ∧ q.rr = s.rr ∧ q.nr 8 = 0 ∧ q.nr 35 = s.nr 35+s.nr 41 ∧
      ∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → q.nr j = s.nr j
  have hop (q r : ArithmeticState) (h : preserve q) (alive : r.halted = false)
      (nat : r.nm = q.nm) (real : r.rm = q.rm) (regs : r.rr = q.rr)
      (keep : ∀ j, j ∉ ([0,9,10,11,12,31,32,33,34,51] : List ℕ) → r.nr j = q.nr j) : preserve r := by
    obtain ⟨_,hn,hr,hrr,hz,h35,hkeep⟩ := h
    refine ⟨alive,nat.trans hn,real.trans hr,regs.trans hrr,
      (keep 8 (by decide)).trans hz,(keep 35 (by decide)).trans h35,?_⟩
    intro j safe
    exact (keep j (by
      simp only [List.mem_cons,List.mem_singleton] at safe ⊢
      tauto)).trans (hkeep j safe)
  have pack (ticks : ℕ) (q : ArithmeticState) (path : f^[ticks] s = q)
      (cost : ticks ≤ 23+2*bound) (state : preserve q)
      (arrived : match reconcileLogRow (s.nr 39) word with
        | none => q.pc = pre.length+54
        | some i => q.pc = pre.length+108 ∧ q.nr 34 = i ∧ q.nr 51 = 1) :
      ∃ ticks ≤ 23+2*bound, let t := f^[ticks] s; t.halted = false ∧ t.nm = s.nm ∧
        t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 8 = 0 ∧ t.nr 35 = s.nr 35+s.nr 41 ∧
        (∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → t.nr j = s.nr j) ∧
        match reconcileLogRow (s.nr 39) word with
        | none => t.pc = pre.length+54
        | some i => t.pc = pre.length+108 ∧ t.nr 34 = i ∧ t.nr 51 = 1 := by
    refine ⟨ticks,cost,?_⟩
    rw [path]
    obtain ⟨a,b,c,d,e,g,h⟩ := state
    exact ⟨a,b,c,d,e,g,h,arrived⟩
  have read := schedulerReconcile_logHead pre post dispatch s pc live more
  dsimp only at read
  by_cases small : word ≤ 6*s.nr 39
  · rw [if_pos small,if_pos small,if_pos small] at read
    let u := f^[11] s
    have up : u.pc = pre.length+65 := by rw [show u = _ from read]
    have uState : preserve u := by
      rw [show u = _ from read]
      refine ⟨live,rfl,rfl,rfl,by simp [zero],by simp,?_⟩
      intro j safe
      simp only [List.mem_cons,List.mem_singleton,not_or] at safe
      simp [Function.update_of_ne,safe]
    have halfBound : u.nr 31 < smallDivisor false * 2^bits := by
      rw [show u = _ from read]
      simpa [word,bits] using scanImported_schedulerQuotient_word_bound false height small
    obtain ⟨qTicks,qCost,qAt,qLive,qValue,qNat,qReal,qRegs,qKeep⟩ :=
      schedulerReconcile_quotient pre post dispatch false u bits up uState.1
        (by rw [show u = _ from read]; simp [bits]) uState.2.2.2.2.1
        (by rw [show u = _ from read]; simp) (by rw [show u = _ from read]; simp) halfBound
    let q := f^[qTicks] u
    have qPath : f^[qTicks+11] s = q := Function.iterate_add_apply f qTicks 11 s
    have qState : preserve q := hop u q uState qLive qNat qReal qRegs (by
      intro j safe
      simp only [List.mem_cons,List.mem_singleton,not_or] at safe
      exact qKeep j (by tauto) (by tauto) (by tauto) (by tauto) (by tauto))
    have half : q.nr 33 = word/2 := qValue.trans (by rw [show u = _ from read]; simp [word,smallDivisor])
    have number : q.nr 31 = word := (qKeep 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [show u = _ from read]; simp [word])
    have bank := schedulerReconcile_logBank pre post dispatch q qAt qLive qState.2.2.2.2.1
    dsimp only at bank
    rw [number,half] at bank
    have atIndex (r : ArithmeticState) (realBank : Bool) (cost : ℕ)
        (path : f^[cost] s = r) (rState : preserve r)
        (rAt : r.pc = pre.length+(if realBank then 105 else 102))
        (budget : cost+3 ≤ 23+2*bound)
        (selected : reconcileLogRow (s.nr 39) word = if r.nr 33 < s.nr 39 then some (r.nr 33) else none) :
        ∃ ticks ≤ 23+2*bound, let t := f^[ticks] s; t.halted = false ∧ t.nm = s.nm ∧
          t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 8 = 0 ∧ t.nr 35 = s.nr 35+s.nr 41 ∧
          (∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → t.nr j = s.nr j) ∧
          match reconcileLogRow (s.nr 39) word with
          | none => t.pc = pre.length+54
          | some i => t.pc = pre.length+108 ∧ t.nr 34 = i ∧ t.nr 51 = 1 := by
      have finish := schedulerReconcile_logIndex pre post dispatch r realBank rAt rState.1 rState.2.2.2.2.1
      rw [rState.2.2.2.2.2.2 39 (by decide)] at finish
      let t := f^[3] r
      have equation : f^[3+cost] s = t := by rw [Function.iterate_add_apply f 3 cost,path]
      apply pack (3+cost) t equation (by omega)
      · rw [show t = _ from finish]
        refine hop r _ rState ?_ ?_ ?_ ?_ ?_
        · exact rState.1
        · rfl
        · rfl
        · rfl
        · intro j safe
          simp only [List.mem_cons,List.mem_singleton,not_or] at safe
          simp [Function.update_of_ne,safe]
      · rw [show t = _ from finish,selected]
        by_cases inside : r.nr 33 < s.nr 39 <;> simp [inside,show s.nr 39 ≤ r.nr 33 ↔ ¬ r.nr 33 < s.nr 39 by omega]
    by_cases natural : word ≤ 2*(word/2)
    · rw [if_pos natural] at bank
      by_cases header : word/2 = 0
      · rw [if_pos header] at bank
        let t := f^[3] q
        have equation : f^[3+(qTicks+11)] s = t := by rw [Function.iterate_add_apply f 3,qPath]
        apply pack _ t equation (by omega)
        · rw [show t = _ from bank]
          refine hop q _ qState ?_ ?_ ?_ ?_ ?_
          · exact qLive
          · rfl
          · rfl
          · rfl
          · intro j safe
            exact Function.update_of_ne (by intro equ; subst j; exact safe (by decide)) _ _
        · rw [show t = _ from bank]
          have wordZero : word = 0 := by omega
          simp [reconcileLogRow,small,wordZero]
      · rw [if_neg header] at bank
        let r := f^[9] q
        have rPath : f^[9+(qTicks+11)] s = r := by rw [Function.iterate_add_apply f 9,qPath]
        have rState : preserve r := by
          rw [show r = _ from bank]
          refine hop q _ qState ?_ ?_ ?_ ?_ ?_
          · exact qLive
          · rfl
          · rfl
          · rfl
          · intro j safe
            simp only [List.mem_cons,List.mem_singleton,not_or] at safe
            simp [Function.update_of_ne,safe]
        have numerator : r.nr 31 = word/2-1 := by rw [show r = _ from bank]; simp
        have divisorBound : r.nr 31 < smallDivisor true * 2^bits := by
          rw [numerator]
          have large := scanImported_schedulerQuotient_word_bound true height small
          change word < smallDivisor true * 2^bits at large
          omega
        obtain ⟨k,kCost,uAt,uLive,uIndex,uNat,uReal,uRegs,uKeep⟩ :=
          schedulerReconcile_quotient pre post dispatch true r bits (by rw [show r = _ from bank]; rfl) rState.1
            (by rw [show r = _ from bank]; simp [bits,qState.2.2.2.2.2.2 2 (by decide)]) rState.2.2.2.2.1
            (by rw [show r = _ from bank]; simp) (by rw [show r = _ from bank]; simp) divisorBound
        let out := f^[k] r
        have outState : preserve out := hop r out rState uLive uNat uReal uRegs (by
          intro j safe
          simp only [List.mem_cons,List.mem_singleton,not_or] at safe
          exact uKeep j (by tauto) (by tauto) (by tauto) (by tauto) (by tauto))
        apply atIndex out false (k+(9+(qTicks+11))) (by rw [Function.iterate_add_apply f k,rPath]) outState uAt (by omega)
        rw [show out.nr 33 = _ from uIndex,numerator]
        simp [reconcileLogRow,small,natural,header,smallDivisor]
    · rw [if_neg natural] at bank
      let r := f^[2] q
      have rState : preserve r := by
        rw [show r = _ from bank]
        refine hop q _ qState ?_ ?_ ?_ ?_ ?_
        · exact qLive
        · rfl
        · rfl
        · rfl
        · intro j safe
          exact Function.update_of_ne (by intro equ; subst j; exact safe (by decide)) _ _
      apply atIndex r true (2+(qTicks+11)) (by rw [Function.iterate_add_apply f 2,qPath]) rState
        (by rw [show r = _ from bank]; rfl) (by omega)
      rw [show r.nr 33 = word/2 by rw [show r = _ from bank]; simp [half]]
      simp [reconcileLogRow,small,natural]
  · rw [if_neg small,if_neg small,if_neg small] at read
    let t := f^[7] s
    apply pack 7 t rfl (by omega)
    · rw [show t = _ from read]
      refine ⟨live,rfl,rfl,rfl,by simp [zero],by simp,?_⟩
      intro j safe
      simp only [List.mem_cons,List.mem_singleton,not_or] at safe
      simp [Function.update_of_ne,safe]
    · rw [show t = _ from read]
      simp [reconcileLogRow,small]

/-- Visit the interval between the old and new heights. At the end of
the interval the machine is at the first log instruction. -/
theorem schedulerReconcile_scanHeight (pre post : List ArithmeticInstruction) (dispatch height : ℕ)
    (valid : (ℕ → Option Edge) → ArithmeticState → Prop) (target : ℕ → Option Edge) (rowCost : ℕ)
    (unwritten : ∀ rows s t, valid rows s → t.nm = s.nm → t.rm = s.rm → t.halted = s.halted →
      (∀ j, j ≠ 34 → t.nr j = s.nr j) → valid rows t)
    (replace : ∀ rows i (s : ArithmeticState), valid rows s →
      s.halted = false → s.pc = pre.length+108 → s.nr 34 = i → s.nr 39 = height → s.nr 52 = i → s.nr 51 = 0 →
      ∃ ticks ≤ rowCost,
        let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
        valid (Function.update rows i (target i)) t ∧ t.halted = false ∧ t.pc = pre.length+51 ∧
        t.nr 39 = height ∧ t.nr 52 = i+1 ∧ t.nr 51 = 0 ∧ t.nr 8 = 0)
    (rows : ℕ → Option Edge) (first remaining : ℕ) (s : ArithmeticState)
    (ready : valid rows s) (live : s.halted = false) (pc : s.pc = pre.length+51)
    (cursor : s.nr 52 = first) (high : s.nr 39 = height) (range : first+remaining = height)
    (phase : s.nr 51 = 0) (zero : s.nr 8 = 0) :
    ∃ ticks ≤ remaining*(3+rowCost)+1,
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      valid ((List.range' first remaining).foldl (fun table i => Function.update table i (target i)) rows) t ∧
      t.halted = false ∧ t.pc = pre.length+54 ∧ t.nr 39 = height ∧ t.nr 51 = 0 ∧ t.nr 8 = 0 := by
  let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
  induction remaining generalizing rows first s with
  | zero =>
    have taken := schedulerReconcile_boundary pre post dispatch s pc live zero
    dsimp only at taken
    rw [cursor,high,if_pos (by omega : height ≤ first)] at taken
    refine ⟨1,by simp,?_⟩
    rw [Function.iterate_one,taken]
    exact ⟨unwritten rows s _ ready rfl rfl rfl (fun _ _ => rfl),live,rfl,high,phase,zero⟩
  | succ k ih =>
    have taken := schedulerReconcile_boundary pre post dispatch s pc live zero
    dsimp only at taken
    rw [cursor,high,if_neg (by omega : ¬ height ≤ first)] at taken
    let q := f^[3] s
    have qEq : q = {s with pc := pre.length+108,nr := Function.update s.nr 34 first} := taken
    have qReady : valid rows q := by
      rw [qEq]
      exact unwritten rows s _ ready rfl rfl rfl (fun j h => by simp [h])
    obtain ⟨ticks,cost,qRows,tLive,tPC,tHigh,tCursor,tPhase,tZero⟩ :=
      replace rows first q qReady (by rw [qEq]; exact live) (by rw [qEq]) (by rw [qEq]; simp)
        (by rw [qEq]; simpa using high) (by rw [qEq]; simpa using cursor) (by rw [qEq]; simpa using phase)
    let t := f^[ticks] q
    obtain ⟨more,moreCost,rowsFinal,liveFinal,pcFinal,highFinal,phaseFinal,zeroFinal⟩ :=
      ih (Function.update rows first (target first)) (first+1) t qRows tLive tPC tCursor tHigh (by omega) tPhase tZero
    refine ⟨more+(ticks+3),?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · rw [Function.iterate_add_apply f more,Function.iterate_add_apply f ticks]
      simp only [List.range'_succ,List.foldl_cons]
      exact ⟨rowsFinal,liveFinal,pcFinal,highFinal,phaseFinal,zeroFinal⟩

/-- Run the real log loop. The only semantic operation on the graph is
the indexed row replacement, shared with the height-difference loop. -/
theorem schedulerReconcile_scanLog (pre post : List ArithmeticInstruction) (dispatch bits height stride : ℕ)
    (fits : height ≤ 2^bits) (positive : 0 < stride) (alignedStride : stride = 8*2^bits)
    (valid : (ℕ → Option Edge) → ArithmeticState → Prop) (target : ℕ → Option Edge)
    (rowCost : ℕ)
    (unwritten : ∀ rows s t, valid rows s → t.nm = s.nm → t.rm = s.rm →
      (∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → t.nr j = s.nr j) →
      valid rows t)
    (replace : ∀ rows words (s : ArithmeticState) i, valid rows s →
      ReconcileLogCursor bits height stride words s → s.pc = pre.length+108 → s.nr 34 = i → s.nr 51 = 1 →
      ∃ ticks ≤ rowCost,
        let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
        valid (Function.update rows i (target i)) t ∧ ReconcileLogCursor bits height stride words t ∧
        t.pc = pre.length+54)
    (rows : ℕ → Option Edge) (words : List ℕ) (s : ArithmeticState)
    (ready : valid rows s) (log : ReconcileLogCursor bits height stride words s) (pc : s.pc = pre.length+54) :
    let quotient := 1+(bits+4)*(11+4*(bits+4))
    ∃ ticks ≤ words.length*(23+2*quotient+rowCost),
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      valid ((words.filterMap (reconcileLogRow height)).foldl
        (fun table i => Function.update table i (target i)) rows) t ∧
      ReconcileLogCursor bits height stride [] t ∧ t.pc = pre.length+54 := by
  let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
  let quotient := 1+(bits+4)*(11+4*(bits+4))
  let charge := 23+2*quotient+rowCost
  induction words generalizing rows s with
  | nil => exact ⟨0,by simp,ready,log,pc⟩
  | cons word rest ih =>
    obtain ⟨live,zero,width,high,spacing,endAt,cells,first,aligned⟩ := log
    have more : s.nr 35 < s.nr 40 := by
      rw [endAt]
      simp only [List.length_cons,Nat.add_mul,one_mul]
      omega
    have decoded := schedulerReconcile_logStep pre post dispatch s pc live more zero (by rwa [high,width])
    dsimp only at decoded
    rw [width,high,show s.nm (s.nr 35) = word by simpa using cells ⟨0,by simp⟩] at decoded
    obtain ⟨ticks,cost,alive,nat,real,_,z,next,keep,atRow⟩ := decoded
    let q := f^[ticks] s
    have qReady : valid rows q := unwritten rows s q ready nat real keep
    have qLog : ReconcileLogCursor bits height stride rest q := by
      refine ⟨alive,z,(keep 2 (by decide)).trans width,(keep 39 (by decide)).trans high,
        (keep 41 (by decide)).trans spacing,?_,?_,?_⟩
      · rw [keep 40 (by decide),next,spacing,endAt,List.length_cons,Nat.add_mul,one_mul]
        omega
      · intro i
        have old := cells ⟨i.val+1,by have := i.isLt; simpa using this⟩
        rw [next,spacing,nat]
        simpa [Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using old
      · refine ⟨first+1,?_⟩
        rw [next,spacing,aligned,keep 56 (by decide),scanImported_ledgerLogAddress_add,alignedStride,one_mul]
    cases selection : reconcileLogRow height word with
    | none =>
      rw [selection] at atRow
      obtain ⟨later,laterCost,finalValid,finalLog,finalPC⟩ := ih rows q qReady qLog atRow
      refine ⟨later+ticks,?_,?_⟩
      · have firstCost : ticks ≤ 23+2*quotient := cost
        have tailCost : later ≤ rest.length*charge := laterCost
        change later+ticks ≤ (rest.length+1)*charge
        rw [Nat.add_mul,one_mul]
        dsimp only [charge]
        exact Nat.add_le_add tailCost (firstCost.trans (Nat.le_add_right _ _))
      · rw [Function.iterate_add_apply f later ticks]
        simp only [List.filterMap_cons,selection]
        exact ⟨finalValid,finalLog,finalPC⟩
    | some index =>
      rw [selection] at atRow
      obtain ⟨replaceTicks,replacementCost,newRows,newLog,newPC⟩ :=
        replace rows rest q index qReady qLog atRow.1 atRow.2.1 atRow.2.2
      obtain ⟨later,laterCost,finalValid,finalLog,finalPC⟩ :=
        ih (Function.update rows index (target index)) (f^[replaceTicks] q) newRows newLog newPC
      refine ⟨later+(replaceTicks+ticks),?_,?_⟩
      · have firstCost : ticks ≤ 23+2*quotient := cost
        have tailCost : later ≤ rest.length*charge := laterCost
        change later+(replaceTicks+ticks) ≤ (rest.length+1)*charge
        rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add tailCost (by
          rw [Nat.add_comm replaceTicks]
          exact Nat.add_le_add firstCost replacementCost)
      · rw [Function.iterate_add_apply f later,Function.iterate_add_apply f replaceTicks]
        simp only [List.filterMap_cons,selection,List.foldl_cons]
        exact ⟨finalValid,finalLog,finalPC⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (pre post : List ArithmeticInstruction) (dispatch childPC : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length) (live : s.halted = false),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let t := f^[12*s.nr 2+33] s
    t.pc = pre.length+42 ∧ t.halted = false ∧
    t.nr 36 = (readOutput (activeChildState s childPC)).length ∧
    t.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0 ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 36 → j ≠ 45 → t.nr j = s.nr j)) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+42) (live : s.halted = false),
    let ticks := if s.nr 36 ≤ s.nr 37 then 7 else 6
    let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
    t = {s with
      pc := pre.length+51
      nr := Function.update (Function.update (Function.update (Function.update (Function.update
        s.nr 8 0) 51 0) 35 (s.nr 38)) 52 (min (s.nr 36) (s.nr 37))) 39 (max (s.nr 36) (s.nr 37))}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+51) (live : s.halted = false) (zero : s.nr 8 = 0),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    if s.nr 39 ≤ s.nr 52 then f s = {s with pc := pre.length+54}
    else f^[3] s = {s with pc := pre.length+108,nr := Function.update s.nr 34 (s.nr 52)}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+321) (live : s.halted = false),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let zero := Function.update s.nr 8 0
    if s.nr 51 = 0 then f^[5] s =
        {s with pc := pre.length+51,nr := Function.update (Function.update zero 9 1) 52 (s.nr 52+1)}
    else f^[2] s = {s with pc := pre.length+54,nr := zero}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false) (finished : s.nr 40 ≤ s.nr 35),
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[5] s =
      {s with pc := dispatch,nr := Function.update (Function.update (Function.update s.nr 8 0) 12 (s.nr 61)) 1 1}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false)
    (more : s.nr 35 < s.nr 40),
    let word := s.nm (s.nr 35)
    let fits := word ≤ 6*s.nr 39
    let nr := Function.update (Function.update (Function.update s.nr 31 word) 35 (s.nr 35+s.nr 41)) 0 (6*s.nr 39)
    let prepare := Function.update (Function.update (Function.update (Function.update nr 9 1) 0 4) 32 (s.nr 2+4)) 33 0
    let ticks := if fits then 11 else 7
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s =
      {s with pc := if fits then pre.length+65 else pre.length+54,nr := if fits then prepare else nr}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (three : Bool) (s : ArithmeticState) (bits : ℕ)
    (pc : s.pc = pre.length+(if three then 88 else 65)) (live : s.halted = false)
    (left : s.nr 32 = bits) (zero : s.nr 8 = 0) (one : s.nr 9 = 1) (initial : s.nr 33 = 0)
    (bound : s.nr 31 < smallDivisor three * 2^bits),
    ∃ ticks ≤ 1+bits*(11+4*bits),
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      t.pc = pre.length+(if three then 102 else 79) ∧ t.halted = false ∧
      t.nr 33 = s.nr 31/smallDivisor three ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 32 → j ≠ 33 → t.nr j = s.nr j)) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+79) (live : s.halted = false) (zero : s.nr 8 = 0),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let half := s.nr 33
    let regs := Function.update s.nr 0 (2*half)
    if s.nr 31 ≤ 2*half then
      if half = 0 then f^[3] s = {s with pc := pre.length+54,nr := regs}
      else f^[9] s = {s with
        pc := pre.length+88
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          regs 9 1) 31 (half-1)) 0 4) 32 (s.nr 2+4)) 33 0}
    else f^[2] s = {s with pc := pre.length+105,nr := regs}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (realBank : Bool) (pc : s.pc = pre.length+(if realBank then 105 else 102))
    (live : s.halted = false) (zero : s.nr 8 = 0),
    (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[3] s =
      {s with
        pc := if s.nr 39 ≤ s.nr 33 then pre.length+54 else pre.length+108
        nr := Function.update (Function.update s.nr 51 1) 34 (s.nr 33)}) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch : ℕ)
    (s : ArithmeticState) (pc : s.pc = pre.length+54) (live : s.halted = false)
    (more : s.nr 35 < s.nr 40) (zero : s.nr 8 = 0) (height : s.nr 39 ≤ 2^s.nr 2),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let decoded := reconcileLogRow (s.nr 39) (s.nm (s.nr 35))
    let bound := 1+(s.nr 2+4)*(11+4*(s.nr 2+4))
    ∃ ticks ≤ 23+2*bound,
      let t := f^[ticks] s
      t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 35 = s.nr 35+s.nr 41 ∧
      (∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → t.nr j = s.nr j) ∧
      match decoded with
      | none => t.pc = pre.length+54
      | some i => t.pc = pre.length+108 ∧ t.nr 34 = i ∧ t.nr 51 = 1) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch height : ℕ)
    (valid : (ℕ → Option Edge) → ArithmeticState → Prop) (target : ℕ → Option Edge) (rowCost : ℕ)
    (unwritten : ∀ rows s t, valid rows s → t.nm = s.nm → t.rm = s.rm → t.halted = s.halted →
      (∀ j, j ≠ 34 → t.nr j = s.nr j) → valid rows t)
    (replace : ∀ rows i (s : ArithmeticState), valid rows s →
      s.halted = false → s.pc = pre.length+108 → s.nr 34 = i → s.nr 39 = height → s.nr 52 = i → s.nr 51 = 0 →
      ∃ ticks ≤ rowCost,
        let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
        valid (Function.update rows i (target i)) t ∧ t.halted = false ∧ t.pc = pre.length+51 ∧
        t.nr 39 = height ∧ t.nr 52 = i+1 ∧ t.nr 51 = 0 ∧ t.nr 8 = 0)
    (rows : ℕ → Option Edge) (first remaining : ℕ) (s : ArithmeticState)
    (ready : valid rows s) (live : s.halted = false) (pc : s.pc = pre.length+51)
    (cursor : s.nr 52 = first) (high : s.nr 39 = height) (range : first+remaining = height)
    (phase : s.nr 51 = 0) (zero : s.nr 8 = 0),
    ∃ ticks ≤ remaining*(3+rowCost)+1,
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      valid ((List.range' first remaining).foldl (fun table i => Function.update table i (target i)) rows) t ∧
      t.halted = false ∧ t.pc = pre.length+54 ∧ t.nr 39 = height ∧ t.nr 51 = 0 ∧ t.nr 8 = 0) ∧
  (∀ (pre post : List ArithmeticInstruction) (dispatch bits height stride : ℕ)
    (fits : height ≤ 2^bits) (positive : 0 < stride) (alignedStride : stride = 8*2^bits)
    (valid : (ℕ → Option Edge) → ArithmeticState → Prop) (target : ℕ → Option Edge)
    (rowCost : ℕ)
    (unwritten : ∀ rows s t, valid rows s → t.nm = s.nm → t.rm = s.rm →
      (∀ j, j ∉ ([0,8,9,10,11,12,31,32,33,34,35,51] : List ℕ) → t.nr j = s.nr j) →
      valid rows t)
    (replace : ∀ rows words (s : ArithmeticState) i, valid rows s →
      ReconcileLogCursor bits height stride words s → s.pc = pre.length+108 → s.nr 34 = i → s.nr 51 = 1 →
      ∃ ticks ≤ rowCost,
        let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
        valid (Function.update rows i (target i)) t ∧ ReconcileLogCursor bits height stride words t ∧
        t.pc = pre.length+54)
    (rows : ℕ → Option Edge) (words : List ℕ) (s : ArithmeticState)
    (ready : valid rows s) (log : ReconcileLogCursor bits height stride words s) (pc : s.pc = pre.length+54),
    let quotient := 1+(bits+4)*(11+4*(bits+4))
    ∃ ticks ≤ words.length*(23+2*quotient+rowCost),
      let t := (arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post))^[ticks] s
      valid ((words.filterMap (reconcileLogRow height)).foldl
        (fun table i => Function.update table i (target i)) rows) t ∧
      ReconcileLogCursor bits height stride [] t ∧ t.pc = pre.length+54) :=
  ⟨@schedulerReconcile_setup,
    @schedulerReconcile_begin,
    @schedulerReconcile_boundary,
    @schedulerReconcile_continue,
    @schedulerReconcile_finish,
    @schedulerReconcile_logHead,
    @schedulerReconcile_quotient,
    @schedulerReconcile_logBank,
    @schedulerReconcile_logIndex,
    @schedulerReconcile_logStep,
    @schedulerReconcile_scanHeight,
    @schedulerReconcile_scanLog⟩

#print axioms solution
