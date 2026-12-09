-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_blocks_linked
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:06:40.44205+00:00
-- url     : https://prove2.me/submissions/216aa279-2541-4cc2-b757-3008ce06c043

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def Safe (xs : BankProgram) : Prop := ∀ i∈xs, i.direct
private theorem safeDirect {xs : BankProgram} (h : Safe xs) : xs.direct := by
  intro i j
  exact ⟨fun hx=>h _ hx,fun hx=>h _ hx⟩
private theorem directSafe {xs : BankProgram} (h : xs.direct) : Safe xs := by
  intro i hi
  cases i with
  | fetch | put | count | pop => trivial
  | core cmd =>
    cases cmd with
    | load i j => exact (h i j).1 hi
    | store i j => exact (h i j).2 hi
    | _ => trivial
@[simp] private theorem safeNil : Safe [] := by intro i hi; simp at hi
@[simp] private theorem safeCons (x : BankInstr) (xs : BankProgram) : Safe (x::xs) ↔ x.direct ∧ Safe xs :=
  List.forall_mem_cons
@[simp] private theorem safeAppend (x y : BankProgram) : Safe (x++y) ↔ Safe x ∧ Safe y := List.forall_mem_append
private theorem safeFlat {α : Type} (xs : List α) (f : α→BankProgram) (h : ∀ i∈xs, Safe (f i)) : Safe (xs.flatMap f) := by
  intro x hx; obtain ⟨i,hi,hx⟩:=List.mem_flatMap.mp hx; exact h i hi x hx
private theorem offsetOk {i : BankInstr} (base : ℕ) (h : i.direct) : (i.offsetRegs base).direct := by
  cases i with
  | core op => cases op <;> trivial
  | _ => trivial
@[simp] private theorem safeShift {xs : BankProgram} (base : ℕ) (h : Safe xs) : Safe (xs.map (BankInstr.offsetRegs base)) := by
  intro x hx; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact offsetOk _ (h i hi)
@[simp] private theorem loadSafe (dst value : ℕ) : Safe (loadNat dst value) := by
  rw [loadNat,safeCons]
  refine ⟨trivial,safeFlat _ _ ?_⟩
  intro bit _; split <;> simp [BankInstr.direct,inc]
@[simp] private theorem markSafe (a n : ℕ) : Safe (mark a n) := by
  intro x hx; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
  split <;> trivial
@[simp] private theorem choiceSafe (r : ℕ) (loc : Label→ℕ) (image : Fin 3→Label) : Safe (choose r loc image) := by
  simp [choose,neg,dec,jump,BankInstr.direct]
private theorem blockSafe (hc : SourceCoroutineSpec) (hj : StreamingJobStepSpec) (R : Program) (cap initSteps : ℕ)
    (loc : Label→ℕ) (l : Label) : Safe (block R cap initSteps loc l) := by
  cases l with
  | liveImage b => exact directSafe (hj _ R).1
  | initImage b => exact directSafe (hj _ R).1
  | jobImage b => exact directSafe (hj _ R).1
  | workerImage => exact directSafe (hc _ seededSnapshot).1
  | _ =>
    simp [block,replayIngress,phaseClockCode,retirementBankCode,leafPrefix,writeNext,popQueue,pushQueue,
      queuePop,queuePush,bgToJob,jobToBg,swapRegs,virtualWord,neg,jump,inc,dec,clear,NativeFIFO.copy,
      BankInstr.direct,BankInstr.offsetRegs,Instr.offsetRegs]

private theorem labelMembership (l : Label) : l∈labels := by
  cases l <;> first | decide | (rename_i b; fin_cases b <;> decide)
private theorem uniqueLabels : labels.Nodup := by decide
private theorem blockSize (R : Program) (cap initSteps : ℕ) (left right : Label→ℕ) (l : Label) :
    (block R cap initSteps left l).length=(block R cap initSteps right l).length := by
  cases l <;> simp [block,choose,sourceLayout,JobLayout.code,JobLayout.pre,CoroutineLayout.code,
    replayIngress,replayPayload,retirementBankCode,phaseClockCode]
private theorem computeAddresses (xs : List Label) (f : Label→ℕ) (n : ℕ) (l : Label) (nodup : xs.Nodup) (inside : l∈xs) :
    (labelOffsets (xs.map fun y=>(y,f y)) n).lookup l=some (n+((xs.takeWhile (fun x=>decide (x≠l))).map f).sum) := by
  induction xs generalizing n with
  | nil => simp at inside
  | cons x xs ih =>
    obtain ⟨xout,noTail⟩:=List.nodup_cons.mp nodup
    by_cases same:l=x
    · subst l; simp [labelOffsets,List.lookup]
    · have htail : l∈xs := (List.mem_cons.mp inside).resolve_left same
      have keyFalse : (l==x)=false := by change decide (l=x)=false; simp [same]
      simp [labelOffsets,List.lookup,keyFalse,Ne.symm same,ih _ noTail htail,Nat.add_assoc]

private theorem getAtPrefix (xs : List Label) (f : Label→BankProgram) (l : Label) (i : ℕ)
    (h : l∈xs) (hi : i<(f l).length) :
    (xs.flatMap f)[((xs.takeWhile (fun x=>decide (x≠l))).map (fun x=>(f x).length)).sum+i]?=(f l)[i]? := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases same:l=x
    · subst l; simpa using List.getElem?_append_left (l₂:=xs.flatMap f) hi
    · have htail: l∈xs:=(List.mem_cons.mp h).resolve_left same
      simp only [List.flatMap_cons]
      simpa [same,Ne.symm same,List.getElem?_append,Nat.add_assoc] using ih htail
theorem solution (hc : SourceCoroutineSpec) (hj : StreamingJobStepSpec) : LinkedProgramSpec := by
  intro R cap initSteps
  let loc:=address R cap initSteps
  let len:=fun l=>(block R cap initSteps (fun _=>0) l).length
  refine ⟨safeDirect (safeFlat labels _ (fun l _=>blockSafe hc hj R cap initSteps loc l)),?_⟩
  intro l i hi
  have pos : loc l=((labels.takeWhile (fun x=>decide (x≠l))).map len).sum := by
    have result:=computeAddresses labels len 0 l uniqueLabels (labelMembership l)
    change ((labelOffsets (labels.map fun x=>(x,len x)) 0).lookup l).getD 0=_
    rw [result]; simp
  have share : len=fun x=>(block R cap initSteps loc x).length :=
    funext (fun x=>blockSize R cap initSteps _ loc x)
  change (labels.flatMap (block R cap initSteps loc))[loc l+i]?=_
  rw [pos,share]
  exact getAtPrefix labels _ l i (labelMembership l) hi
