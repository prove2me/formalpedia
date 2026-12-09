-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_snapshot_slice
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:31:20.655645+00:00
-- url     : https://prove2.me/submissions/ff43416f-3d7c-4e7b-95af-aeb5b1b81c17

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

private def put {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) : BankConfig w :=
  {c with cpu:={c.cpu.assign i v with pc:=loc}}

private def go {w : ℕ} (c : BankConfig w) (loc : ℕ) : BankConfig w :=
  {c with cpu:={c.cpu with pc:=loc}}

@[simp] private theorem readPut {w : ℕ} (c : BankConfig w) (loc i : ℕ) (v : BitVec w) (a : ℕ) :
    (put c loc i v).cpu.mem a = if a=i then v else c.cpu.mem a := by
  by_cases h : a=i <;> simp [h,put,Config.assign,Function.update]

@[simp] private theorem readGo {w : ℕ} (c : BankConfig w) (loc a : ℕ) :
    (go c loc).cpu.mem a = c.cpu.mem a := rfl

private theorem next {w t : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c x y : BankConfig w}
    (h : bankRun L ω c t=x) (g : bankStep L ω x=y) : bankRun L ω c (t+1)=y := by
  change (bankStep L ω)^[t+1] c=_
  rw [Function.iterate_succ_apply']
  change bankStep L ω (bankRun L ω c t)=y
  rw [h]; exact g

private theorem addAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.add i j k))) (v : BitVec w) (hv : c.cpu.mem j+c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]

private theorem subAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.sub i j k))) (v : BitVec w) (hv : c.cpu.mem j-c.cpu.mem k=v) :
    bankStep L ω c = put c (ep+1) i v := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]


private theorem branchAt {w i ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.bltz i label))) (v : Bool)
    (hv : (c.cpu.mem i).msb=v) : bankStep L ω c = go c (if v then label else ep+1) := by
  cases v <;> simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go,hv]

private theorem jumpAt {w ep label : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (hp : c.cpu.pc=ep) (h : L[ep]?=some (.core (.jmp label))) : bankStep L ω c = go c label := by
  simp [bankStep,step,hp,h,List.getElem?_map,BankInstr.coreOpcode,go]

private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b<2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a<b) := by
  cases w with
  | zero =>
    have ha' : a=0 := by simpa using ha
    have hb' : b=0 := by simpa using hb
    simp [ha',hb']
  | succ w =>
    have ha' : (BitVec.ofNat (w+1) a).toNat = a := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at ha
      rw [pow_succ]; omega
    have hb' : (BitVec.ofNat (w+1) b).toNat=b := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      simp only [Nat.succ_sub_one] at hb
      rw [pow_succ]; omega
    rw [BitVec.msb_eq_decide,decide_eq_decide]
    by_cases h : a<b
    · have h' : BitVec.ofNat (w+1) a < BitVec.ofNat (w+1) b := by change (BitVec.ofNat (w+1) a).toNat < (BitVec.ofNat (w+1) b).toNat; simpa only [ha',hb'] using h
      rw [BitVec.toNat_sub_of_lt h',ha',hb']
      simp only [Nat.succ_sub_one,pow_succ] at *
      omega
    · have h' : BitVec.ofNat (w+1) b ≤ BitVec.ofNat (w+1) a := by
        change (BitVec.ofNat (w+1) b).toNat ≤ (BitVec.ofNat (w+1) a).toNat
        rw [ha',hb']; omega
      rw [BitVec.toNat_sub_of_le h',ha',hb']
      simp only [Nat.succ_sub_one] at *
      omega


private theorem selectMem {w : ℕ} (d : BankConfig w) (b i : ℕ) : i∈bankKeys d b ↔ d.cells (b,i) ≠ 0 := by
  constructor
  · intro hm
    obtain ⟨⟨j,a⟩,hmem,hkey⟩:=Finset.mem_image.mp hm
    obtain ⟨hcell,hb⟩:=Finset.mem_filter.mp hmem
    change j=b at hb
    change a=i at hkey
    subst j; subst a
    exact Finsupp.mem_support_iff.mp hcell
  · intro hm
    exact Finset.mem_image.mpr ⟨(b,i),Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hm,rfl⟩,rfl⟩

private theorem currentSpace {w : ℕ} (b : ℕ) (c d : BankConfig w) (s : Config w)
    (hc : ∀ i,d.cells (b,i)=s.mem i) (other : ∀ k ≠ b, ∀ i,d.cells (k,i)=c.cells (k,i)) :
    (d.cells.support.card : ℕ∞) = (otherBankCells c b : ℕ∞)+usedCells s := by
  have aux : ∀ (k : ℕ×ℕ), k.1 ≠ b → d.cells k=c.cells k := fun k h => other k.1 h k.2
  have same : d.cells.support.filter (fun k => k.1 ≠ b)=c.cells.support.filter (fun k => k.1 ≠ b) := by
    ext k
    by_cases h : k.1=b
    · simp [h]
    · simp [h,Finsupp.mem_support_iff,aux k h]
  have inj : Set.InjOn (Prod.snd : ℕ×ℕ → ℕ) (↑(d.cells.support.filter (fun k => k.1=b)) : Set (ℕ×ℕ)) := by
    intro x hx y hy he
    apply Prod.ext _ he
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have setEq : {i : ℕ | s.mem i ≠ 0}=(bankKeys d b : Set ℕ) := by
    ext i; simp only [Set.mem_ofPred_eq,Finset.mem_coe,selectMem,hc]
  have total:=Finset.card_filter_add_card_filter_not (s:=d.cells.support) (fun k => k.1=b)
  unfold otherBankCells usedCells
  rw [setEq,Set.encard_coe_eq_coe_finsetCard,bankKeys,Finset.card_image_of_injOn inj,←Nat.cast_add,←same]
  exact congrArg (fun z : ℕ => (z:ℕ∞)) (total.symm.trans (Nat.add_comm _ _))

private theorem sourceNext {w : ℕ} (R : Program) (η : ℕ → BitVec w) (s : Config w) (r : ℕ) :
    run R η s (r+1)=step R η (run R η s r) := Function.iterate_succ_apply' _ _ _


private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl

private abbrev seed := NativeFIFO.seededSnapshot

private def silent : Instr→Bool
  | .coin _ | .write _ => false
  | _ => true
private theorem allSilent : seed.all silent=true := by decide
private theorem noCoin (p i : ℕ) : seed[p]?≠some (.coin i) := by
  intro h;have yes:=List.all_eq_true.mp allSilent _ (List.mem_of_getElem? h);simp [silent] at yes
private theorem sourceIO {w : ℕ} (η : ℕ→BitVec w) (s : Config w) (empty:s.input=[]) :
    (step seed η s).input=[] ∧ (step seed η s).coinPos=s.coinPos := by
  cases mem:seed[s.pc]? with
  | none=>simp [step,mem,empty]
  | some op=>
    cases op with
    | coin i=>exact (noCoin s.pc i mem).elim
    | read i=>simp [step,mem,empty]
    | bltz j y=>simp [step,mem];split <;> simp [empty]
    | _=>simp [step,mem,Config.assign,empty]

private def Mutable (base i : ℕ) : Prop :=
  i<2 ∨ i=Reg.tmp ∨ i=Reg.remaining ∨ i=Reg.workReady ∨ base ≤ i ∧ i < base+seed.length
private structure Shell {w : ℕ} (c d : BankConfig w) (regs : Finset ℕ) : Prop where
  reg : ∀ i∉regs,d.cpu.mem i=c.cpu.mem i
  cells : d.cells=c.cells
  input : d.cpu.input=c.cpu.input
  output : d.cpu.output=c.cpu.output
  coins : d.cpu.coinPos=c.cpu.coinPos
private def QuietRun {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (ticks : ℕ) :=
  ∀ j ≤ ticks, (bankRun L ω c j).cells=c.cells

private structure SmallBlocks (L : BankProgram) (loc : Label→ℕ) : Prop where
  begin : ∀ i < 5, L[loc .workSlice+i]?=(block [] 0 0 loc .workSlice)[i]?
  tick : ∀ i < 7, L[loc .workTick+i]?=(block [] 0 0 loc .workTick)[i]?
  done : ∀ i < 2, L[loc .workDone+i]?=(block [] 0 0 loc .workDone)[i]?
  next : ∀ i, L[loc .initSlice]? ≠ some (.core (.read i))

private def WLayout (R : Program) (loc : Label→ℕ) : CoroutineLayout :=
  ⟨loc .workerImage,workerMarks R,snapshotBank,loc .workTick,loc .trap,loc .workDone,loc .trap,false,false⟩

private theorem baseLo (R : Program) : 128 ≤ workerMarks R := by unfold workerMarks;omega
private theorem realBlocks (link : LinkedProgramSpec) (R : Program) (cap quota : ℕ) :
    let L:=program R cap quota;let loc:=address R cap quota;
    SmallBlocks L loc ∧ ∀ i<((WLayout R loc).code seed).length,
      L[loc .workerImage+i]?=((WLayout R loc).code seed)[i]? := by
  intro L loc
  have atBlock:=(link R cap quota).2
  refine ⟨⟨fun i hi=>atBlock .workSlice i hi,fun i hi=>atBlock .workTick i hi,fun i hi=>atBlock .workDone i hi,?_⟩,
    fun i hi=>atBlock .workerImage i hi⟩
  intro j eq
  have a:=atBlock .initSlice 0 (by change 0<10;decide)
  change L[loc .initSlice+0]?=some (.core (.sub Reg.tmp Reg.initReady Reg.one)) at a
  rw [Nat.add_zero,eq] at a;cases a
private theorem startWorker {w : ℕ} {L : BankProgram} {loc : Label→ℕ} (h:SmallBlocks L loc)
    (ω : ℕ→BitVec w) (c : BankConfig w) (quota : ℕ) (hp:c.cpu.pc=loc .workSlice)
    (one:c.cpu.mem Reg.one=1) (zero:c.cpu.mem Reg.zero=0) (hready:c.cpu.mem Reg.workReady=0)
    (q:c.cpu.mem Reg.workQuota=BitVec.ofNat w quota) (sign:1<2^(w-1)) :
    let d:=bankRun L ω c 4; d.cpu.pc=loc .workTick ∧ d.cpu.mem Reg.remaining=BitVec.ofNat w quota ∧
    Shell c d {Reg.tmp,Reg.remaining} ∧ QuietRun L ω c 4 := by
  have negOne : ((0:BitVec w)-1).msb=true := by
    change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true;rw [smallDiff _ _ (by omega) sign];decide
  let x1:=put c (loc .workSlice+1) Reg.tmp ((0:BitVec w)-1)
  have p1: L[loc .workSlice+0]?=some (.core (.sub Reg.tmp Reg.workReady Reg.one)):=h.begin 0 (by decide)
  have h1: bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt (ep:=loc .workSlice+0) hp p1 _ (by simp [one,zero,hready,q]))
  let x2:=go x1 (loc .workSlice+3)
  have p2: L[loc .workSlice+1]?=some (.core (.bltz Reg.tmp (loc .workSlice+3))):=h.begin 1 (by decide)
  have h2: bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .workSlice+1) rfl p2 true (by simpa [x1,one,zero,hready,q] using negOne))
  let x3:=put x2 (loc .workSlice+4) Reg.remaining (BitVec.ofNat w quota)
  have p3: L[loc .workSlice+3]?=some (.core (.add Reg.remaining Reg.workQuota Reg.zero)):=h.begin 3 (by decide)
  have h3: bankRun L ω c 3=x3:=next h2 (addAt (ep:=loc .workSlice+3) rfl p3 _ (by simp [x2,x1,one,zero,hready,q]))
  let x4:=go x3 (loc .workTick)
  have p4: L[loc .workSlice+4]?=some (.core (.jmp (loc .workTick))):=h.begin 4 (by decide)
  have h4: bankRun L ω c 4=x4:=next h3 (jumpAt (ep:=loc .workSlice+4) rfl p4)
  dsimp only;rw [h4]
  refine ⟨rfl,?_,?_,?_⟩
  · simp [x4,x3,x2,x1,one,zero,hready,q]
  · refine ⟨?_,rfl,rfl,rfl,rfl⟩
    intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    have h_tmp:i≠Reg.tmp:=by tauto
    have h_remaining:i≠Reg.remaining:=by tauto
    simp [x4,x3,x2,x1,h_tmp,h_remaining]
  · intro j hj;interval_cases j
    · rfl
    · rw [h1];rfl
    · rw [h2];rfl
    · rw [h3];rfl
    · rw [h4];rfl
private theorem finishWorker {w : ℕ} {L : BankProgram} {loc : Label→ℕ} (h:SmallBlocks L loc)
    (ω : ℕ→BitVec w) (c : BankConfig w) (hp:c.cpu.pc=loc .workDone)
    (one:c.cpu.mem Reg.one=1) (zero:c.cpu.mem Reg.zero=0) :
    let d:=bankRun L ω c 2;d.cpu.pc=loc .initSlice ∧ d.cpu.mem Reg.workReady=1 ∧
    Shell c d {Reg.workReady} ∧ QuietRun L ω c 2 := by
  let x1:=put c (loc .workDone+1) Reg.workReady (1)
  have p1: L[loc .workDone+0]?=some (.core (.add Reg.workReady Reg.one Reg.zero)):=h.done 0 (by decide)
  have h1: bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (addAt (ep:=loc .workDone+0) hp p1 _ (by simp [one,zero]))
  let x2:=go x1 (loc .initSlice)
  have p2: L[loc .workDone+1]?=some (.core (.jmp (loc .initSlice))):=h.done 1 (by decide)
  have h2: bankRun L ω c 2=x2:=next h1 (jumpAt (ep:=loc .workDone+1) rfl p2)
  dsimp only;rw [h2]
  refine ⟨rfl,?_,?_,?_⟩
  · simp [x2,x1,one,zero]
  · refine ⟨?_,rfl,rfl,rfl,rfl⟩
    intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    have h_workReady:i≠Reg.workReady:=by tauto
    simp [x2,x1,h_workReady]
  · intro j hj;interval_cases j
    · rfl
    · rw [h1];rfl
    · rw [h2];rfl
private theorem tickWorker {w : ℕ} {L : BankProgram} {loc : Label→ℕ} (h:SmallBlocks L loc)
    (ω : ℕ→BitVec w) (c : BankConfig w) (rem svc : ℕ) (hp:c.cpu.pc=loc .workTick)
    (one:c.cpu.mem Reg.one=1) (zero:c.cpu.mem Reg.zero=0) (r:c.cpu.mem Reg.remaining=BitVec.ofNat w rem)
    (s:c.cpu.mem Reg.service=BitVec.ofNat w svc) (wide:rem+svc+2<2^(w-1)) :
    ∃ t, t≤5 ∧ let d:=bankRun L ω c t;d.cpu.pc=(if rem=0 ∧ svc=0 then loc .initSlice else loc .workerImage) ∧
      d.cpu.mem Reg.remaining=BitVec.ofNat w (rem-1) ∧ Shell c d {Reg.tmp,Reg.remaining} ∧ QuietRun L ω c t := by
  have negOne : ((0:BitVec w)-1).msb=true := by
    change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true;rw [smallDiff _ _ (by omega) (by omega)];decide
  cases rem with
  | succ rem=>
    have notNeg : (BitVec.ofNat w rem).msb=false := by
      simpa [BitVec.ofNat_add] using smallDiff (w:=w) (rem+1) 1 (by omega) (by omega)
    have no : ¬(rem+1=0 ∧ svc=0):=by omega
    let x1:=put c (loc .workTick+1) Reg.tmp (BitVec.ofNat w rem)
    have p1: L[loc .workTick+0]?=some (.core (.sub Reg.tmp Reg.remaining Reg.one)):=h.tick 0 (by decide)
    have h1: bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt (ep:=loc .workTick+0) hp p1 _ (by simp [one,zero,r,s,BitVec.ofNat_add]))
    let x2:=go x1 (loc .workTick+2)
    have p2: L[loc .workTick+1]?=some (.core (.bltz Reg.tmp (loc .workTick+4))):=h.tick 1 (by decide)
    have h2: bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .workTick+1) rfl p2 false (by simpa [x1,one,zero,r,s,BitVec.ofNat_add] using notNeg))
    let x3:=put x2 (loc .workTick+3) Reg.remaining (BitVec.ofNat w rem)
    have p3: L[loc .workTick+2]?=some (.core (.add Reg.remaining Reg.tmp Reg.zero)):=h.tick 2 (by decide)
    have h3: bankRun L ω c 3=x3:=next h2 (addAt (ep:=loc .workTick+2) rfl p3 _ (by simp [x2,x1,one,zero,r,s,BitVec.ofNat_add]))
    let x4:=go x3 (loc .workerImage)
    have p4: L[loc .workTick+3]?=some (.core (.jmp (loc .workerImage))):=h.tick 3 (by decide)
    have h4: bankRun L ω c 4=x4:=next h3 (jumpAt (ep:=loc .workTick+3) rfl p4)
    refine ⟨4,by decide,?_⟩
    dsimp only;rw [h4]
    refine ⟨by simp [no];rfl,?_,?_,?_⟩
    · simp [x4,x3,x2,x1,one,zero,r,s,BitVec.ofNat_add]
    · refine ⟨?_,rfl,rfl,rfl,rfl⟩
      intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      have h_tmp:i≠Reg.tmp:=by tauto
      have h_remaining:i≠Reg.remaining:=by tauto
      simp [x4,x3,x2,x1,h_tmp,h_remaining]
    · intro j hj;interval_cases j
      · rfl
      · rw [h1];rfl
      · rw [h2];rfl
      · rw [h3];rfl
      · rw [h4];rfl
  | zero=>
    cases svc with
    | zero=>
      have zsvc: c.cpu.mem Reg.service=0:=s
      let x1:=put c (loc .workTick+1) Reg.tmp ((0:BitVec w)-1)
      have p1: L[loc .workTick+0]?=some (.core (.sub Reg.tmp Reg.remaining Reg.one)):=h.tick 0 (by decide)
      have h1: bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt (ep:=loc .workTick+0) hp p1 _ (by simp [one,zero,r,s,zsvc]))
      let x2:=go x1 (loc .workTick+4)
      have p2: L[loc .workTick+1]?=some (.core (.bltz Reg.tmp (loc .workTick+4))):=h.tick 1 (by decide)
      have h2: bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .workTick+1) rfl p2 true (by simpa [x1,one,zero,r,s,zsvc] using negOne))
      let x3:=put x2 (loc .workTick+5) Reg.tmp ((0:BitVec w)-1)
      have p3: L[loc .workTick+4]?=some (.core (.sub Reg.tmp Reg.service Reg.one)):=h.tick 4 (by decide)
      have h3: bankRun L ω c 3=x3:=next h2 (subAt (ep:=loc .workTick+4) rfl p3 _ (by simp [x2,x1,one,zero,r,s,zsvc]))
      let x4:=go x3 (loc .initSlice)
      have p4: L[loc .workTick+5]?=some (.core (.bltz Reg.tmp (loc .initSlice))):=h.tick 5 (by decide)
      have h4: bankRun L ω c 4=x4:=next h3 (branchAt (ep:=loc .workTick+5) rfl p4 true (by simpa [x3,x2,x1,one,zero,r,s,zsvc] using negOne))
      refine ⟨4,by decide,?_⟩
      dsimp only;rw [h4]
      refine ⟨by simp [go];rfl,?_,?_,?_⟩
      · simp [x4,x3,x2,x1,one,zero,r,s,zsvc]
      · refine ⟨?_,rfl,rfl,rfl,rfl⟩
        intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        have h_tmp:i≠Reg.tmp:=by tauto
        have h_remaining:i≠Reg.remaining:=by tauto
        simp [x4,x3,x2,x1,h_tmp,h_remaining]
      · intro j hj;interval_cases j
        · rfl
        · rw [h1];rfl
        · rw [h2];rfl
        · rw [h3];rfl
        · rw [h4];rfl
    | succ svc=>
      have zsvc: c.cpu.mem Reg.service=BitVec.ofNat w (svc+1):=s
      have posSvc : (BitVec.ofNat w svc).msb=false := by
        simpa [BitVec.ofNat_add] using smallDiff (w:=w) (svc+1) 1 (by omega) (by omega)
      let x1:=put c (loc .workTick+1) Reg.tmp ((0:BitVec w)-1)
      have p1: L[loc .workTick+0]?=some (.core (.sub Reg.tmp Reg.remaining Reg.one)):=h.tick 0 (by decide)
      have h1: bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt (ep:=loc .workTick+0) hp p1 _ (by simp [one,zero,r,s,zsvc,BitVec.ofNat_add]))
      let x2:=go x1 (loc .workTick+4)
      have p2: L[loc .workTick+1]?=some (.core (.bltz Reg.tmp (loc .workTick+4))):=h.tick 1 (by decide)
      have h2: bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .workTick+1) rfl p2 true (by simpa [x1,one,zero,r,s,zsvc,BitVec.ofNat_add] using negOne))
      let x3:=put x2 (loc .workTick+5) Reg.tmp (BitVec.ofNat w svc)
      have p3: L[loc .workTick+4]?=some (.core (.sub Reg.tmp Reg.service Reg.one)):=h.tick 4 (by decide)
      have h3: bankRun L ω c 3=x3:=next h2 (subAt (ep:=loc .workTick+4) rfl p3 _ (by simp [x2,x1,one,zero,r,s,zsvc,BitVec.ofNat_add]))
      let x4:=go x3 (loc .workTick+6)
      have p4: L[loc .workTick+5]?=some (.core (.bltz Reg.tmp (loc .initSlice))):=h.tick 5 (by decide)
      have h4: bankRun L ω c 4=x4:=next h3 (branchAt (ep:=loc .workTick+5) rfl p4 false (by simpa [x3,x2,x1,one,zero,r,s,zsvc,BitVec.ofNat_add] using posSvc))
      let x5:=go x4 (loc .workerImage)
      have p5: L[loc .workTick+6]?=some (.core (.jmp (loc .workerImage))):=h.tick 6 (by decide)
      have h5: bankRun L ω c 5=x5:=next h4 (jumpAt (ep:=loc .workTick+6) rfl p5)
      refine ⟨5,by decide,?_⟩
      dsimp only;rw [h5]
      refine ⟨by simp [go];rfl,?_,?_,?_⟩
      · simp [x5,x4,x3,x2,x1,one,zero,r,s,zsvc,BitVec.ofNat_add]
      · refine ⟨?_,rfl,rfl,rfl,rfl⟩
        intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi
        have h_tmp:i≠Reg.tmp:=by tauto
        have h_remaining:i≠Reg.remaining:=by tauto
        simp [x5,x4,x3,x2,x1,h_tmp,h_remaining]
      · intro j hj;interval_cases j
        · rfl
        · rw [h1];rfl
        · rw [h2];rfl
        · rw [h3];rfl
        · rw [h4];rfl
        · rw [h5];rfl
private theorem alreadyReady {w : ℕ} {L : BankProgram} {loc : Label→ℕ} (h:SmallBlocks L loc)
    (ω : ℕ→BitVec w) (c : BankConfig w) (hp:c.cpu.pc=loc .workSlice)
    (one:c.cpu.mem Reg.one=1) (ready:c.cpu.mem Reg.workReady=1) :
    let d:=bankRun L ω c 3;d.cpu.pc=loc .initSlice ∧ d.cpu.mem Reg.workReady=1 ∧
    Shell c d {Reg.tmp} ∧ QuietRun L ω c 3 := by
  have notNeg:(0:BitVec w).msb=false:=by simp
  let x1:=put c (loc .workSlice+1) Reg.tmp (0)
  have p1: L[loc .workSlice+0]?=some (.core (.sub Reg.tmp Reg.workReady Reg.one)):=h.begin 0 (by decide)
  have h1: bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt (ep:=loc .workSlice+0) hp p1 _ (by simp [one,ready]))
  let x2:=go x1 (loc .workSlice+2)
  have p2: L[loc .workSlice+1]?=some (.core (.bltz Reg.tmp (loc .workSlice+3))):=h.begin 1 (by decide)
  have h2: bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .workSlice+1) rfl p2 false (by simp [x1]))
  let x3:=go x2 (loc .initSlice)
  have p3: L[loc .workSlice+2]?=some (.core (.jmp (loc .initSlice))):=h.begin 2 (by decide)
  have h3: bankRun L ω c 3=x3:=next h2 (jumpAt (ep:=loc .workSlice+2) rfl p3)
  dsimp only;rw [h3]
  refine ⟨rfl,?_,?_,?_⟩
  · simp [x3,x2,x1,one,ready]
  · refine ⟨?_,rfl,rfl,rfl,rfl⟩
    intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    have h_tmp:i≠Reg.tmp:=by tauto
    simp [x3,x2,x1,h_tmp]
  · intro j hj;interval_cases j
    · rfl
    · rw [h1];rfl
    · rw [h2];rfl
    · rw [h3];rfl

private structure World {w : ℕ} (R : Program) (origin d : BankConfig w) (s : Config w) : Prop where
  marks : SourcePCMarks d (workerMarks R) seed.length s.pc
  bank : ∀ i,d.cells (snapshotBank,i)=s.mem i
  other : ∀ b≠snapshotBank,∀ i,d.cells (b,i)=origin.cells (b,i)
  regs : ∀ i, ¬Mutable (workerMarks R) i → d.cpu.mem i=origin.cpu.mem i
  input : d.cpu.input=origin.cpu.input
  output : d.cpu.output=origin.cpu.output
  coins : d.cpu.coinPos=origin.cpu.coinPos

private theorem shellWorld {w : ℕ} {R : Program} {o c d : BankConfig w} {s : Config w} {regs : Finset ℕ}
    (world:World R o c s) (sh:Shell c d regs) (affected:∀i∈regs,i<128 ∧ Mutable (workerMarks R) i) : World R o d s := by
  have low:=baseLo R
  refine ⟨?_,fun i=>sh.cells▸world.bank i,fun b hb i=>sh.cells▸world.other b hb i,?_,sh.input.trans world.input,
    sh.output.trans world.output,sh.coins.trans world.coins⟩
  · intro j hj
    exact (sh.reg _ (fun h=>by have small:=(affected _ h).1;omega)).trans (world.marks j hj)
  · intro i outside;exact (sh.reg i (fun h=>outside (affected i h).2)).trans (world.regs i outside)

private theorem countdownMutable (R : Program) :
    ∀ i∈({Reg.tmp,Reg.remaining}:Finset ℕ),i<128 ∧ Mutable (workerMarks R) i := by
  intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl <;> simp [Mutable,Reg.tmp,Reg.remaining]
private theorem readyMutable (R : Program) :
    ∀ i∈({Reg.workReady}:Finset ℕ),i<128 ∧ Mutable (workerMarks R) i := by
  intro i hi;simp only [Finset.mem_singleton] at hi;subst i;simp [Mutable,Reg.workReady]

private def workCount (n q svc : ℕ) := if svc=0 then min n q else n
private def readyFlag (n q svc : ℕ) := decide (n<q ∨ svc≠0)

private theorem resumeCount {n q svc : ℕ} (h:¬(q=0 ∧ svc=0)) :
    workCount (n+1) q svc=workCount n (q-1) svc+1 ∧ readyFlag (n+1) q svc=readyFlag n (q-1) svc := by
  by_cases positive : svc=0
  · simp [positive,workCount,readyFlag] at *;omega
  · simp [positive,workCount,readyFlag]

private def AtSpace {w : ℕ} (o : BankConfig w) (η : ℕ→BitVec w) (s : Config w) (n : ℕ) (z : BankConfig w) :=
  ∃ i ≤ n, (z.cells.support.card:ℕ∞) ≤ (otherBankCells o snapshotBank:ℕ∞)+usedCells (run seed η s i)+1
private def Along {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (prop : BankConfig w→Prop) := ∀ j ≤ n,prop (bankRun L ω c j)
private theorem atNow {w n : ℕ} {R : Program} {o c : BankConfig w} {s : Config w} (world:World R o c s)
    (η : ℕ→BitVec w) {z : BankConfig w} (h:z.cells.support.card ≤ c.cells.support.card+1) : AtSpace o η s n z := by
  refine ⟨0,Nat.zero_le _,?_⟩
  have measured:=currentSpace snapshotBank o c s world.bank world.other
  have lifted : (z.cells.support.card:ℕ∞) ≤ (c.cells.support.card:ℕ∞)+1 := by exact_mod_cast h
  exact lifted.trans_eq (congrArg (fun x:ℕ∞=>x+1) measured)
private theorem quietAlong {w n a : ℕ} {R : Program} {o c : BankConfig w} {s : Config w} {L : BankProgram}
    {ω : ℕ→BitVec w} (world:World R o c s) (η : ℕ→BitVec w) (h:QuietRun L ω c a) :
    Along L ω c a (AtSpace o η s n) := by
  intro j hj;apply atNow world η; rw [h j hj];omega
private theorem traceJoin {w a b : ℕ} {L : BankProgram} {ω : ℕ→BitVec w} {c : BankConfig w} {p : BankConfig w→Prop}
    (x:Along L ω c a p) (y:Along L ω (bankRun L ω c a) b p) : Along L ω c (a+b) p := by
  intro j hj
  by_cases early:j ≤ a
  · exact x j early
  · obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le (show a ≤ j by omega);rw [runAdd];exact y q (by omega)
private theorem shifted {w : ℕ} (η : ℕ→BitVec w) (s : Config w) (j : ℕ) :
    run seed η (step seed η s) j=run seed η s (j+1) := (Function.iterate_succ_apply _ _ _).symm
private theorem atNext {w n : ℕ} {o z : BankConfig w} {η : ℕ→BitVec w} {s : Config w}
    (h:AtSpace o η (step seed η s) n z) : AtSpace o η s (n+1) z := by
  obtain ⟨i,hi,ok⟩:=h;refine ⟨i+1,by omega,?_⟩;rwa [←shifted]

private theorem runningExit (R : Program) (loc : Label→ℕ) {w : ℕ} (s : Config w) (empty:s.input=[])
    (running:jobRunning seed s) : (WLayout R loc).exit (VirtualStep.decode seed[s.pc]?)=loc .workTick := by
  cases h:seed[s.pc]? with
  | none=>simp [jobRunning,h] at running
  | some op=>cases op <;> simp [jobRunning,h,empty] at running <;> rfl
private theorem stoppedExit (R : Program) (loc : Label→ℕ) {w : ℕ} (s : Config w)
    (halted:IsCompleted seed s) : (WLayout R loc).exit (VirtualStep.decode seed[s.pc]?)=loc .workDone := by
  obtain ⟨⟨i,h⟩,_⟩:=halted;rw [h];rfl
private theorem stoppedStep {w : ℕ} (η : ℕ→BitVec w) (s : Config w) (done:IsCompleted seed s) : step seed η s=s := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=done;simp [step,cmd,inp]

private theorem coreCall {w : ℕ} (core : SourceCoroutineSpec) (R : Program) (loc : Label→ℕ) (L : BankProgram)
    (link : ∀ i<((WLayout R loc).code seed).length,L[loc .workerImage+i]?=((WLayout R loc).code seed)[i]?)
    (ω η : ℕ→BitVec w) (o c : BankConfig w) (s : Config w) (world:World R o c s)
    (hw:0<w) (hp:c.cpu.pc=loc .workerImage) (one:c.cpu.mem Reg.one=1) (zero:c.cpu.mem Reg.zero=0) (empty:s.input=[]) :
    let v:=step seed η s;
    ∃ t, t ≤ 290 ∧ let d:=bankRun L ω c t;d.cpu.pc=(WLayout R loc).exit (VirtualStep.decode seed[s.pc]?) ∧
      World R o d v ∧ (∀ i, 2 ≤ i → i<128 → d.cpu.mem i=c.cpu.mem i) ∧
      ∀ j ≤ t, (bankRun L ω c j).cells.support.card ≤ c.cells.support.card+1 := by
  let α:=WLayout R loc
  have base:128 ≤ workerMarks R :=baseLo R
  have base6:6 ≤ α.base:=by change 6 ≤ workerMarks R;omega
  obtain ⟨t,_,time,pc,marks,bank,others,regs,inp,outp,coins,peak⟩:=(core α seed).2 L link w ω η c s hw base6 hp one zero world.marks
    (by change false= !s.input.isEmpty;simp [empty]) world.bank
    (fun i x xs _ impossible=>by rw [empty] at impossible;cases impossible) (fun i cmd=>(noCoin _ _ cmd).elim)
  have eqCoin := (sourceIO η s empty).2
  refine ⟨t,time,pc,⟨marks,bank,fun b hb i=>(others b hb i).trans (world.other b hb i),?_,inp.trans world.input,?_,?_⟩,?_,peak⟩
  · intro i keep
    have safe:i ≥ 2 ∧ (i<α.base ∨ α.base+seed.length ≤ i) := by
      change i≥2 ∧ (i<workerMarks R ∨ workerMarks R+seed.length ≤ i);unfold Mutable at keep;omega
    exact (regs i safe.1 safe.2).trans (world.regs i keep)
  · simp [α,WLayout] at outp;exact outp.trans world.output
  · rw [coins,eqCoin,Nat.sub_self,Nat.add_zero,world.coins]
  · intro i lo hi;exact regs i lo (Or.inl (show i<workerMarks R by omega))

private theorem ticker {w : ℕ} (core : SourceCoroutineSpec) (R : Program) (loc : Label→ℕ) (L : BankProgram)
    (blocks : SmallBlocks L loc)
    (link : ∀ i<((WLayout R loc).code seed).length,L[loc .workerImage+i]?=((WLayout R loc).code seed)[i]?)
    (ω η : ℕ→BitVec w) (o c : BankConfig w) (s : Config w) (n q svc : ℕ) (world : World R o c s)
    (hw:0<w) (hp:c.cpu.pc=loc .workTick) (one:c.cpu.mem Reg.one=1) (zero:c.cpu.mem Reg.zero=0)
    (rem:c.cpu.mem Reg.remaining=BitVec.ofNat w q) (service:c.cpu.mem Reg.service=BitVec.ofNat w svc)
    (wide:q+svc+2<2^(w-1)) (hready:c.cpu.mem Reg.workReady=0) (empty:s.input=[])
    (live:∀i<n,jobRunning seed (run seed η s i)) (done:IsCompleted seed (run seed η s n)) :
    let charges:=workCount n q svc;
    ∃ t, t ≤ 300*(charges+1) ∧ let d:=bankRun L ω c t; d.cpu.pc=loc .initSlice ∧
      d.cpu.mem Reg.workReady=(if readyFlag n q svc then 1 else 0) ∧
      World R o d (run seed η s charges) ∧ Along L ω c t (AtSpace o η s charges) := by
  dsimp only
  obtain ⟨a,ma,apc,newQ,sh,silent⟩:=tickWorker blocks ω c q svc hp one zero rem service wide
  let x:=bankRun L ω c a
  have W:World R o x s:=shellWorld world sh (countdownMutable R)
  have nextOne:x.cpu.mem Reg.one=1:=(sh.reg _ (by decide)).trans one
  have nextZero:x.cpu.mem Reg.zero=0:=(sh.reg _ (by decide)).trans zero
  have nextService:x.cpu.mem Reg.service=BitVec.ofNat w svc:=(sh.reg _ (by decide)).trans service
  have nextFlag:x.cpu.mem Reg.workReady=0:=(sh.reg _ (by decide)).trans hready
  by_cases skip:q=0 ∧ svc=0
  · obtain ⟨rfl,rfl⟩:=skip
    refine ⟨a,by simp [workCount];omega,?_,?_,?_,quietAlong world η silent⟩
    · simpa using apc
    · simpa [readyFlag] using nextFlag
    · simpa [workCount,run] using W
  · have pcX:x.cpu.pc=loc .workerImage:=by simpa [skip] using apc
    obtain ⟨b,mb,bpc,V,keep,peak⟩:=coreCall core R loc L link ω η o x s W hw pcX nextOne nextZero empty
    let y:=bankRun L ω x b
    have afterOne:y.cpu.mem Reg.one=1:=(keep _ (by decide) (by decide)).trans nextOne
    have afterZero:y.cpu.mem Reg.zero=0:=(keep _ (by decide) (by decide)).trans nextZero
    cases n with
    | zero=>
      have completed:IsCompleted seed s:=done
      have pcY:y.cpu.pc=loc .workDone:=bpc.trans (stoppedExit R loc s completed)
      obtain ⟨final,flag,sh2,tail⟩:=finishWorker blocks ω y pcY afterOne afterZero
      let z:=bankRun L ω y 2
      have eqRun:bankRun L ω c (a+b+2)=z:=by rw [runAdd,runAdd L ω c a b]
      have stepEq:=stoppedStep η s completed
      have finalW:World R o z s:=stepEq▸shellWorld V sh2 (readyMutable R)
      have countEq:workCount 0 q svc=0:=by simp [workCount]
      have yes:readyFlag 0 q svc=true:=by unfold readyFlag;simp;omega
      refine ⟨a+b+2,by rw [countEq];omega,?_,?_,?_,?_⟩
      · rw [eqRun];exact final
      · rw [eqRun,yes];exact flag
      · rw [eqRun,countEq];exact finalW
      · apply traceJoin
        · apply traceJoin (quietAlong world η silent)
          intro j hj;exact atNow W η (peak j hj)
        · rw [runAdd]
          exact quietAlong (stepEq▸V) η tail
    | succ n=>
      have advancing:jobRunning seed s:=live 0 (Nat.zero_lt_succ n)
      have pcY:y.cpu.pc=loc .workTick:=bpc.trans (runningExit R loc s empty advancing)
      have ry:y.cpu.mem Reg.remaining=BitVec.ofNat w (q-1):=(keep _ (by decide) (by decide)).trans newQ
      have sy:y.cpu.mem Reg.service=BitVec.ofNat w svc:=(keep _ (by decide) (by decide)).trans nextService
      have fy:y.cpu.mem Reg.workReady=0:=(keep _ (by decide) (by decide)).trans nextFlag
      let v:=step seed η s
      have inputV:v.input=[]:=(sourceIO η s empty).1
      have liveV:∀i<n,jobRunning seed (run seed η v i):=by intro i hi;rw [show run seed η v i=run seed η s (i+1) from shifted η s i];exact live _ (by omega)
      have endV:IsCompleted seed (run seed η v n):=by rw [show run seed η v n=run seed η s (n+1) from shifted η s n];exact done
      obtain ⟨u,mu,final,flag,Wz,tail⟩:=ticker core R loc L blocks link ω η o y v n (q-1) svc V hw pcY afterOne afterZero ry sy
        (by omega) fy inputV liveV endV
      obtain ⟨countEq,flagEq⟩:=resumeCount (n:=n) skip
      let z:=bankRun L ω y u
      have eqRun:bankRun L ω c (a+b+u)=z:=by rw [runAdd,runAdd L ω c a b]
      refine ⟨a+b+u,by rw [countEq];omega,?_,?_,?_,?_⟩
      · rw [eqRun];exact final
      · rw [eqRun,flagEq];exact flag
      · rw [eqRun,countEq,←shifted];exact Wz
      · apply traceJoin
        · apply traceJoin (quietAlong world η silent)
          intro j hj;exact atNow W η (peak j hj)
        · rw [runAdd,countEq]
          intro j hj;exact atNext (tail j hj)
termination_by n

private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=>rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

theorem solution (linked : LinkedProgramSpec) (core : SourceCoroutineSpec)
    (R : Program) (cap initSteps : ℕ) :
    let L:=program R cap initSteps;let loc:=address R cap initSteps;
    ∀ (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (q service n : ℕ) (ready : Bool),
      c.cpu.pc=loc .workSlice → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
      c.cpu.mem Reg.workReady=(if ready then 1 else 0) → c.cpu.mem Reg.workQuota=BitVec.ofNat w q →
      c.cpu.mem Reg.service=BitVec.ofNat w service → q+service+2 < 2^(w-1) →
      SourcePCMarks c (workerMarks R) seededSnapshot.length s.pc →
      (∀ a,c.cells (snapshotBank,a)=s.mem a) → s.input=[] →
      (∀ i<n,jobRunning seededSnapshot (run seededSnapshot η s i)) → IsCompleted seededSnapshot (run seededSnapshot η s n) →
      let executed:=if ready then 0 else if service=0 then min n q else n;
      let completed:=ready || decide (n<q ∨ service≠0);
      ∃ ticks, ticks ≤ 300*(executed+2) ∧ let d:=bankRun L ω c ticks;let v:=run seededSnapshot η s executed;
        d.cpu.pc=loc .initSlice ∧ d.cpu.mem Reg.workReady=(if completed then 1 else 0) ∧
        SourcePCMarks d (workerMarks R) seededSnapshot.length v.pc ∧
        (∀ a,d.cells (snapshotBank,a)=v.mem a) ∧
        (∀ b≠snapshotBank,∀ a,d.cells (b,a)=c.cells (b,a)) ∧
        (∀ i, 2 ≤ i → i≠Reg.tmp → i≠Reg.remaining → i≠Reg.workReady →
          (i<workerMarks R ∨ workerMarks R+seededSnapshot.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
        d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
        (∀ j ≤ ticks, ¬ BankCompleted L (bankRun L ω c j)) ∧
        ∀ j ≤ ticks, ∃ i ≤ executed, ((bankRun L ω c j).cells.support.card:ℕ∞) ≤
          (otherBankCells c snapshotBank:ℕ∞)+usedCells (run seededSnapshot η s i)+1 := by
  intro L loc w ω η c s q svc n ready hp one zero flag quota service wide marks banks inp live fin used completed
  obtain ⟨blocks,link⟩:=realBlocks linked R cap initSteps
  have initial:World R c c s:=⟨marks,banks,fun _ _ _=>rfl,fun _ _=>rfl,rfl,rfl,rfl⟩
  have main : ∃ t, t ≤ 300*(used+2) ∧ let d:=bankRun L ω c t;d.cpu.pc=loc .initSlice ∧
      d.cpu.mem Reg.workReady=(if completed then 1 else 0) ∧ World R c d (run seed η s used) ∧
      Along L ω c t (AtSpace c η s used) := by
    cases ready with
    | true=>
      obtain ⟨pc,fr,sh,silent⟩:=alreadyReady blocks ω c hp one flag
      have small:∀i∈({Reg.tmp}:Finset ℕ),i<128 ∧ Mutable (workerMarks R) i:=by
        intro i hi;simp only [Finset.mem_singleton] at hi;subst i;simp [Mutable,Reg.tmp]
      exact ⟨3,by dsimp [used];decide,pc,fr,shellWorld initial sh small,quietAlong initial η silent⟩
    | false=>
      obtain ⟨pc,xq,sh,silent⟩:=startWorker blocks ω c q hp one zero flag quota (by omega)
      let x:=bankRun L ω c 4
      have WX:World R c x s:=shellWorld initial sh (countdownMutable R)
      have hw:0<w:=by
        by_contra hn
        have h:w=0:=by omega
        rw [h] at wide
        simp at wide
      have sv:x.cpu.mem Reg.service=BitVec.ofNat w svc:=(sh.reg _ (by decide)).trans service
      have ff:x.cpu.mem Reg.workReady=0:=(sh.reg _ (by decide)).trans flag
      obtain ⟨t,tBound,tpc,tflag,W,foot⟩:=ticker core R loc L blocks link ω η c x s n q svc WX hw pc
        ((sh.reg _ (by decide)).trans one) ((sh.reg _ (by decide)).trans zero) xq sv wide ff inp live fin
      refine ⟨4+t,?_,?_,?_,?_,traceJoin (quietAlong initial η silent) foot⟩
      · change 4+t ≤ 300*(workCount n q svc+2);omega
      · rw [runAdd];exact tpc
      · rw [runAdd];exact tflag
      · rw [runAdd];exact W
  obtain ⟨t,bound,pc,fr,W,meter⟩:=main
  refine ⟨t,bound,pc,fr,W.marks,W.bank,W.other,?_,W.input,W.output,W.coins,?_,meter⟩
  · intro j low no1 no2 no3 outside
    change j<workerMarks R ∨ workerMarks R+seed.length ≤ j at outside
    apply W.regs;unfold Mutable;omega
  · apply noEarly L ω c t
    intro blocked
    obtain ⟨⟨i,cmd⟩,_⟩:=blocked
    rw [pc] at cmd;exact blocks.next i cmd
