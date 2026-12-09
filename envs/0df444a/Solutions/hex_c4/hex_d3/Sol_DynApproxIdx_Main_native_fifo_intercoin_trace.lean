-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_intercoin_trace
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:06:40.438767+00:00
-- url     : https://prove2.me/submissions/b60a7746-6341-43da-a011-eac3ecddf406

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

open DynBrooks DynApproxIdx.Main.NativeFIFO

private theorem bankOnTape {w : ℕ} (L : BankProgram) (ω η : ℕ→BitVec w) (c : BankConfig w)
    (hword : ∀ i, L[c.cpu.pc]?=some (.core (.coin i)) → ω c.cpu.coinPos=η c.cpu.coinPos) :
    bankStep L ω c=bankStep L η c := by
  cases h:L[c.cpu.pc]? with
  | none => simp [bankStep,h]
  | some instr =>
    cases instr with
    | core op =>
      cases op with
      | coin i => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode,hword i h]
      | _ => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode]
    | _ => simp [bankStep,h]
private theorem hostOnTape {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (ω η : ℕ→BitVec w) (c : HostCursor w)
    (hword : ∀i, L[c.machine.cpu.pc]?=some (.core (.coin i)) → ω c.machine.cpu.coinPos=η c.machine.cpu.coinPos) :
    hostTick L ops last ω c=hostTick L ops last η c := by
  classical
  by_cases hb:BankCompleted L c.machine
  · simp [hostTick,hb]
  · simp [hostTick,hb,bankOnTape L ω η _ hword]
private theorem silentPos {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ)
    (ω : ℕ→BitVec w) (s : HostCursor w) (hc : coinHere L s=false) :
    (hostTick L ops last ω s).machine.cpu.coinPos=s.machine.cpu.coinPos := by
  classical
  by_cases blocked:BankCompleted L s.machine
  · simp only [hostTick,blocked,if_true]
    split <;> try rfl
    split <;> rfl
  · simp only [hostTick,blocked,if_false]
    cases h:L[s.machine.cpu.pc]? with
    | none => simp [bankStep,h]
    | some i =>
      cases i with
      | core cmd =>
        cases cmd with
        | coin x => simp [coinHere,h] at hc
        | read x => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode]; split <;> rfl
        | bltz i target => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode]; split <;> rfl
        | _ => simp [bankStep,h,step,List.getElem?_map,BankInstr.coreOpcode,Config.assign]
      | _ => simp [bankStep,h,Config.assign]
private theorem silentRun {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ) (ω : ℕ→BitVec w)
    (s : HostCursor w) (n : ℕ)
    (hc : ∀ i<n, coinHere L ((hostTick L ops last (fun _=>0))^[i] s)=false) :
    (hostTick L ops last ω)^[n] s=(hostTick L ops last (fun _=>0))^[n] s ∧
    ((hostTick L ops last (fun _=>0))^[n] s).machine.cpu.coinPos=s.machine.cpu.coinPos := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨same,pos⟩:=ih (fun i hi=>hc i (by omega))
    have no:=hc n (by omega)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',same]
    refine ⟨hostOnTape L ops last _ _ _ (fun i h=>?_), (silentPos L ops last _ _ no).trans pos⟩
    let st:=(hostTick L ops last (fun _=>(0:BitVec w)))^[n] s
    change coinHere L st=false at no
    change L[st.machine.cpu.pc]?=some (.core (.coin i)) at h
    unfold coinHere at no
    rw [h] at no
    contradiction

theorem solution : OracleScanSpec := by
  classical
  intro w L ops last tag s ω
  let z : HostCursor w→HostCursor w :=hostTick L ops last (fun _=>0)
  dsimp only
  by_cases h : ∃ n, coinHere L (z^[n] s)=true
  · rw [show hostOracle L ops last tag s=some ⟨tag (z^[Nat.find h] s).operation (z^[Nat.find h] s).machine.cpu.pc,
        fun x=>hostTick L ops last (fun _=>x) (z^[Nat.find h] s)⟩ from dif_pos h]
    let n:=Nat.find h
    have right : coinHere L (z^[n] s)=true:=Nat.find_spec h
    have before (i : ℕ) (hi:i<n) : coinHere L (z^[i] s)=false := by
      exact Bool.eq_false_iff.mpr (Nat.find_min h hi)
    obtain ⟨same,pos⟩:=silentRun L ops last ω s n before
    refine ⟨n,?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [(silentRun L ops last ω s i (fun j hj=>before _ (by omega))).1]
      exact before _ hi
    · rw [same]; exact right
    · rw [same]
    · rw [same]; exact pos
    · rw [Function.iterate_succ_apply',same]
      apply hostOnTape
      intro _ _; change ω (z^[n] s).machine.cpu.coinPos=ω s.machine.cpu.coinPos; rw [pos]
  · rw [show hostOracle L ops last tag s=none from dif_neg h]
    have none (i : ℕ) : coinHere L (z^[i] s)=false := Bool.eq_false_iff.mpr (fun bad=>h ⟨i,bad⟩)
    intro n
    obtain ⟨same,pos⟩:=silentRun L ops last ω s n (fun i _=>none i)
    rw [same]; exact ⟨none _,pos⟩
