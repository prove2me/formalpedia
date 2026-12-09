-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_stages_arrival
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:55:54.48632+00:00
-- url     : https://prove2.me/submissions/5acfe46e-a0d1-4178-9c47-fe35797f512a

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 8000000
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


private theorem bankSpace {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (key : ℕ × ℕ) (v : BitVec w) :
    (f.update key v).support.card ≤ f.support.card+1 :=
  (Finset.card_le_card (Finsupp.support_update_subset f key (b:=v))).trans (Finset.card_insert_le _ _)

private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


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

private noncomputable def store {w : ℕ} (c : BankConfig w) (pc b a : ℕ) (v : BitVec w) : BankConfig w :=
  ⟨{c.cpu with pc:=pc},c.cells.update (b,a) v⟩
@[simp] private theorem storeMem {w : ℕ} (c : BankConfig w) (pc b a i : ℕ) (v : BitVec w) :
    (store c pc b a v).cpu.mem i=c.cpu.mem i :=rfl
@[simp] private theorem coreCells {w : ℕ} (c : BankConfig w) (pc i : ℕ) (v : BitVec w) : (put c pc i v).cells=c.cells :=rfl
@[simp] private theorem goCells {w : ℕ} (c : BankConfig w) (pc : ℕ) : (go c pc).cells=c.cells :=rfl
@[simp] private theorem storedCells {w : ℕ} (c : BankConfig w) (pc b a : ℕ) (v : BitVec w) :
    (store c pc b a v).cells=c.cells.update (b,a) v :=rfl
private theorem storeAt {w b i j ep a : ℕ} {L : BankProgram} {ω : ℕ→BitVec w} {c : BankConfig w}
    (hp:c.cpu.pc=ep) (ins:L[ep]?=some (.put b (.reg i) j)) (ha:(c.cpu.mem i).toNat=a)
    (v : BitVec w) (hv:c.cpu.mem j=v) : bankStep L ω c=store c (ep+1) b a v := by
  simp [bankStep,hp,ins,store,BankKey.eval,ha,hv]
private theorem mulAt {w i j k ep : ℕ} {L : BankProgram} {ω : ℕ→BitVec w} {c : BankConfig w}
    (hp:c.cpu.pc=ep) (ins:L[ep]?=some (.core (.mul i j k))) (val : BitVec w)
    (hv:c.cpu.mem j*c.cpu.mem k=val) : bankStep L ω c=put c (ep+1) i val := by
  simp [bankStep,step,hp,ins,List.getElem?_map,BankInstr.coreOpcode,put,Config.assign,hv]
private theorem word {w a : ℕ} (h:a<2^w) : (BitVec.ofNat w a).toNat=a := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
private theorem subNat (w a b : ℕ) (h:b≤a) : BitVec.ofNat w a-BitVec.ofNat w b=BitVec.ofNat w (a-b) := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le h
  simp [BitVec.ofNat_add]
private theorem oneWord (w : ℕ) (a : ℕ) : BitVec.ofNat w a+1=BitVec.ofNat w (a+1) := by simp [BitVec.ofNat_add]
private theorem succMinusOne (w : ℕ) (a : ℕ) : BitVec.ofNat w (a+1)-1=BitVec.ofNat w a := by simp [BitVec.ofNat_add]
private theorem deletionSuffix (w n pos : ℕ) (valid : pos<n) :
    BitVec.ofNat w (n-1)-BitVec.ofNat w pos=BitVec.ofNat w (n-pos-1) := by
  rw [subNat w (n-1) pos (by omega)];congr 1;omega



private theorem stage_ins (R : Program) (cap initSteps : ℕ) (L : BankProgram) (loc : Label→ℕ)
    (atLabel : ∀ (l : Label) (j : ℕ), j<(block R cap initSteps loc l).length →
      L[loc l+j]?=(block R cap initSteps loc l)[j]?) :
    ∀ (w : ℕ) (ω : ℕ→BitVec w) (c : BankConfig w) (pos letter : ℕ) (n base count tail : ℕ),
      IngressParsed c (.ins pos letter : Op) (loc .edit) (loc .query) → c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength n (.ins pos letter : Op)) →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
      c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w count →
      c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
      1 < 2^(w-1) → base+7*count+7 < 2^w → tail+1 < 2^w →
      (∀ i x,(.ins pos letter : Op)=.ins i x → i≤n) → (∀ i,(.ins pos letter : Op)=.del i → i<n) →
      let edited:=match (.ins pos letter : Op) with | .qry _ _=>false | _=>true;
      let header:=match (.ins pos letter : Op) with | .qry k pat=>[2+k.code,pat.length] | _=>(.ins pos letter : Op).words;
      let plan:=TextScan.ofOp n (.ins pos letter : Op);let words:=if edited then plan.length::TextScan.words plan else [];
      let cells:=words.zipIdx.foldl (fun (f : (ℕ×ℕ)→₀BitVec w) item=>
        f.update (snapshotBank,base+7*count+item.2) (BitVec.ofNat w item.1)) c.cells;
      let after:=match (.ins pos letter : Op) with
        | .ins i x=>queueWrite cells queueBank tail ⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩
        | .del i=>queueWrite cells queueBank tail ⟨1,BitVec.ofNat w i,0⟩
        | .qry _ _=>cells;
      ∃ steps, steps ≤ 40 ∧ let d:=bankRun L ω c steps;
        d.cpu.pc=loc .runLive ∧ d.cells=after ∧ d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧
        d.cpu.coinPos=c.cpu.coinPos ∧ (∀ s : Config w,JobInput d (feed s (.ins pos letter : Op).words) header) ∧
        d.cpu.mem Reg.openCount=BitVec.ofNat w (count+edited.toNat) ∧ d.cpu.mem Reg.tail=BitVec.ofNat w (tail+edited.toNat) ∧
        (∀ i, i∉({Reg.tmp,Reg.ptr,Reg.rawLeft,Reg.headerLeft,Reg.openCount,Reg.tail,
           Reg.queueBase+4,Reg.queueBase+5,Reg.queueBase+6}:Finset ℕ) → d.cpu.mem i=c.cpu.mem i) ∧
        (∀ j ≤ steps, ¬ BankCompleted L (bankRun L ω c j)) ∧ ∀ j ≤ steps,
          (bankRun L ω c j).cells.support.card ≤ c.cells.support.card+10 := by
  intro w ω c pos letter n base count tail pp r3 r4 r5 r84 r85 r87 r93 r96 r65 r66 sign wide tailWide validIns validDel
    edited header plan words cells after
  let A:=base+7*count
  have nonRead (j : ℕ) : L[loc .runLive]?≠some (.core (.read j)) := by
    have op:=atLabel .runLive 0 (by change 0<5;decide)
    change L[loc .runLive+0]?=some (.core (.sub Reg.tmp Reg.live Reg.one)) at op
    change L[loc .runLive]?=some (.core (.sub Reg.tmp Reg.live Reg.one)) at op
    rw [op];intro h;cases h
  have addr (j : ℕ) (hj:j≤7) : (BitVec.ofNat w (A+j)).toNat=A+j :=word (by dsimp [A];omega)
  have tAddr:(BitVec.ofNat w tail).toNat=tail:=word (by omega)
  have neg : ((0:BitVec w)-1).msb=true := by
    change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true;rw [smallDiff _ _ (by omega) sign];decide
  change c.cpu.mem 4=1 at r4
  change c.cpu.mem 5=0 at r5
  change c.cpu.mem 84=BitVec.ofNat w 2 at r84
  change c.cpu.mem 85=BitVec.ofNat w 3 at r85
  change c.cpu.mem 87=BitVec.ofNat w 7 at r87
  change c.cpu.mem 93=BitVec.ofNat w base at r93
  change c.cpu.mem 96=BitVec.ofNat w count at r96
  change c.cpu.mem 65=BitVec.ofNat w tail at r65
  change c.cpu.mem 66=1 at r66
  obtain ⟨hp,input,r16,r17,r18⟩:=pp
  have valid:pos ≤ n:=validIns pos letter rfl
  change c.cpu.mem 3=BitVec.ofNat w (n+1) at r3
  change c.cpu.mem 16=0 at r16
  change c.cpu.mem 17=BitVec.ofNat w (pos) at r17
  change c.cpu.mem 18=BitVec.ofNat w (letter) at r18
  have v1_16:c.cpu.mem 16=0:=r16
  have v1_4:c.cpu.mem 4=1:=r4
  let x1:=put c (loc .edit+1) 24 ((0:BitVec w)-1)
  have p1:L[loc .edit+0]?=some (.core (.sub 24 16 4)):=atLabel .edit 0 (by change 0<3;decide)
  have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt (ep:=loc .edit+0) hp p1 _ (by rw [v1_16,v1_4]))
  have z1:x1.cpu.mem 24=(0:BitVec w)-1:=rfl
  have v2_24:x1.cpu.mem 24=(0:BitVec w)-1:=z1
  let x2:=go x1 (loc .editIns)
  have p2:L[loc .edit+1]?=some (.core (.bltz 24 (loc .editIns))):=atLabel .edit 1 (by change 1<3;decide)
  have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .edit+1) rfl p2 true (by rw [v2_24] <;> exact neg))
  have v3_96:x2.cpu.mem 96=BitVec.ofNat w (count):=r96
  have v3_87:x2.cpu.mem 87=BitVec.ofNat w (7):=r87
  let x3:=put x2 (loc .editIns+1) 25 (BitVec.ofNat w (7*count))
  have p3:L[loc .editIns+0]?=some (.core (.mul 25 96 87)):=atLabel .editIns 0 (by change 0<19;decide)
  have h3:bankRun L ω c 3=x3:=next h2 (mulAt (ep:=loc .editIns+0) rfl p3 _ (by rw [v3_96,v3_87] <;> rw [←BitVec.ofNat_mul,Nat.mul_comm]))
  have z3:x3.cpu.mem 25=BitVec.ofNat w (7*count):=rfl
  have v4_25:x3.cpu.mem 25=BitVec.ofNat w (7*count):=z3
  have v4_93:x3.cpu.mem 93=BitVec.ofNat w (base):=r93
  let x4:=put x3 (loc .editIns+2) 25 (BitVec.ofNat w (A+0))
  have p4:L[loc .editIns+1]?=some (.core (.add 25 25 93)):=atLabel .editIns 1 (by change 1<19;decide)
  have h4:bankRun L ω c 4=x4:=next h3 (addAt (ep:=loc .editIns+1) rfl p4 _ (by rw [v4_25,v4_93] <;> rw [←BitVec.ofNat_add];congr 1;dsimp [A];omega))
  have z4:x4.cpu.mem 25=BitVec.ofNat w (A+0):=rfl
  have v5_25:x4.cpu.mem 25=BitVec.ofNat w (A+0):=z4
  have v5_85:x4.cpu.mem 85=BitVec.ofNat w (3):=r85
  let x5:=store x4 (loc .editIns+3) 3 (A+0) (BitVec.ofNat w (3))
  have p5:L[loc .editIns+2]?=some (.put 3 (.reg 25) 85):=atLabel .editIns 2 (by change 2<19;decide)
  have h5:bankRun L ω c 5=x5:=next h4 (storeAt (ep:=loc .editIns+2) rfl p5 (a:=(A+0)) (by rw [v5_25] <;> exact addr 0 (by decide)) _ v5_85)
  have foot5:x5.cells.support.card ≤ c.cells.support.card+1:=by
    have a1:x5.cells.support.card ≤ x4.cells.support.card+1:=bankSpace _ _ _
    have a2:x4.cells.support.card ≤ c.cells.support.card+0:=le_rfl
    omega
  have v6_25:x5.cpu.mem 25=BitVec.ofNat w (A+0):=z4
  have v6_4:x5.cpu.mem 4=1:=r4
  let x6:=put x5 (loc .editIns+4) 25 (BitVec.ofNat w (A+1))
  have p6:L[loc .editIns+3]?=some (.core (.add 25 25 4)):=atLabel .editIns 3 (by change 3<19;decide)
  have h6:bankRun L ω c 6=x6:=next h5 (addAt (ep:=loc .editIns+3) rfl p6 _ (by rw [v6_25,v6_4] <;> exact oneWord w (A+0)))
  have z6:x6.cpu.mem 25=BitVec.ofNat w (A+1):=rfl
  have v7_25:x6.cpu.mem 25=BitVec.ofNat w (A+1):=z6
  have v7_84:x6.cpu.mem 84=BitVec.ofNat w (2):=r84
  let x7:=store x6 (loc .editIns+5) 3 (A+1) (BitVec.ofNat w (2))
  have p7:L[loc .editIns+4]?=some (.put 3 (.reg 25) 84):=atLabel .editIns 4 (by change 4<19;decide)
  have h7:bankRun L ω c 7=x7:=next h6 (storeAt (ep:=loc .editIns+4) rfl p7 (a:=(A+1)) (by rw [v7_25] <;> exact addr 1 (by decide)) _ v7_84)
  have foot7:x7.cells.support.card ≤ c.cells.support.card+2:=by
    have a1:x7.cells.support.card ≤ x6.cells.support.card+1:=bankSpace _ _ _
    have a2:x6.cells.support.card ≤ c.cells.support.card+1:=foot5
    omega
  have v8_25:x7.cpu.mem 25=BitVec.ofNat w (A+1):=z6
  have v8_4:x7.cpu.mem 4=1:=r4
  let x8:=put x7 (loc .editIns+6) 25 (BitVec.ofNat w (A+2))
  have p8:L[loc .editIns+5]?=some (.core (.add 25 25 4)):=atLabel .editIns 5 (by change 5<19;decide)
  have h8:bankRun L ω c 8=x8:=next h7 (addAt (ep:=loc .editIns+5) rfl p8 _ (by rw [v8_25,v8_4] <;> exact oneWord w (A+1)))
  have z8:x8.cpu.mem 25=BitVec.ofNat w (A+2):=rfl
  have v9_25:x8.cpu.mem 25=BitVec.ofNat w (A+2):=z8
  have v9_17:x8.cpu.mem 17=BitVec.ofNat w (pos):=r17
  let x9:=store x8 (loc .editIns+7) 3 (A+2) (BitVec.ofNat w (pos))
  have p9:L[loc .editIns+6]?=some (.put 3 (.reg 25) 17):=atLabel .editIns 6 (by change 6<19;decide)
  have h9:bankRun L ω c 9=x9:=next h8 (storeAt (ep:=loc .editIns+6) rfl p9 (a:=(A+2)) (by rw [v9_25] <;> exact addr 2 (by decide)) _ v9_17)
  have foot9:x9.cells.support.card ≤ c.cells.support.card+3:=by
    have a1:x9.cells.support.card ≤ x8.cells.support.card+1:=bankSpace _ _ _
    have a2:x8.cells.support.card ≤ c.cells.support.card+2:=foot7
    omega
  have v10_25:x9.cpu.mem 25=BitVec.ofNat w (A+2):=z8
  have v10_4:x9.cpu.mem 4=1:=r4
  let x10:=put x9 (loc .editIns+8) 25 (BitVec.ofNat w (A+3))
  have p10:L[loc .editIns+7]?=some (.core (.add 25 25 4)):=atLabel .editIns 7 (by change 7<19;decide)
  have h10:bankRun L ω c 10=x10:=next h9 (addAt (ep:=loc .editIns+7) rfl p10 _ (by rw [v10_25,v10_4] <;> exact oneWord w (A+2)))
  have z10:x10.cpu.mem 25=BitVec.ofNat w (A+3):=rfl
  have v11_25:x10.cpu.mem 25=BitVec.ofNat w (A+3):=z10
  have v11_85:x10.cpu.mem 85=BitVec.ofNat w (3):=r85
  let x11:=store x10 (loc .editIns+9) 3 (A+3) (BitVec.ofNat w (3))
  have p11:L[loc .editIns+8]?=some (.put 3 (.reg 25) 85):=atLabel .editIns 8 (by change 8<19;decide)
  have h11:bankRun L ω c 11=x11:=next h10 (storeAt (ep:=loc .editIns+8) rfl p11 (a:=(A+3)) (by rw [v11_25] <;> exact addr 3 (by decide)) _ v11_85)
  have foot11:x11.cells.support.card ≤ c.cells.support.card+4:=by
    have a1:x11.cells.support.card ≤ x10.cells.support.card+1:=bankSpace _ _ _
    have a2:x10.cells.support.card ≤ c.cells.support.card+3:=foot9
    omega
  have v12_25:x11.cpu.mem 25=BitVec.ofNat w (A+3):=z10
  have v12_4:x11.cpu.mem 4=1:=r4
  let x12:=put x11 (loc .editIns+10) 25 (BitVec.ofNat w (A+4))
  have p12:L[loc .editIns+9]?=some (.core (.add 25 25 4)):=atLabel .editIns 9 (by change 9<19;decide)
  have h12:bankRun L ω c 12=x12:=next h11 (addAt (ep:=loc .editIns+9) rfl p12 _ (by rw [v12_25,v12_4] <;> exact oneWord w (A+3)))
  have z12:x12.cpu.mem 25=BitVec.ofNat w (A+4):=rfl
  have v13_25:x12.cpu.mem 25=BitVec.ofNat w (A+4):=z12
  have v13_18:x12.cpu.mem 18=BitVec.ofNat w (letter):=r18
  let x13:=store x12 (loc .editIns+11) 3 (A+4) (BitVec.ofNat w (letter))
  have p13:L[loc .editIns+10]?=some (.put 3 (.reg 25) 18):=atLabel .editIns 10 (by change 10<19;decide)
  have h13:bankRun L ω c 13=x13:=next h12 (storeAt (ep:=loc .editIns+10) rfl p13 (a:=(A+4)) (by rw [v13_25] <;> exact addr 4 (by decide)) _ v13_18)
  have foot13:x13.cells.support.card ≤ c.cells.support.card+5:=by
    have a1:x13.cells.support.card ≤ x12.cells.support.card+1:=bankSpace _ _ _
    have a2:x12.cells.support.card ≤ c.cells.support.card+4:=foot11
    omega
  have v14_25:x13.cpu.mem 25=BitVec.ofNat w (A+4):=z12
  have v14_4:x13.cpu.mem 4=1:=r4
  let x14:=put x13 (loc .editIns+12) 25 (BitVec.ofNat w (A+5))
  have p14:L[loc .editIns+11]?=some (.core (.add 25 25 4)):=atLabel .editIns 11 (by change 11<19;decide)
  have h14:bankRun L ω c 14=x14:=next h13 (addAt (ep:=loc .editIns+11) rfl p14 _ (by rw [v14_25,v14_4] <;> exact oneWord w (A+4)))
  have z14:x14.cpu.mem 25=BitVec.ofNat w (A+5):=rfl
  have v15_25:x14.cpu.mem 25=BitVec.ofNat w (A+5):=z14
  have v15_84:x14.cpu.mem 84=BitVec.ofNat w (2):=r84
  let x15:=store x14 (loc .editIns+13) 3 (A+5) (BitVec.ofNat w (2))
  have p15:L[loc .editIns+12]?=some (.put 3 (.reg 25) 84):=atLabel .editIns 12 (by change 12<19;decide)
  have h15:bankRun L ω c 15=x15:=next h14 (storeAt (ep:=loc .editIns+12) rfl p15 (a:=(A+5)) (by rw [v15_25] <;> exact addr 5 (by decide)) _ v15_84)
  have foot15:x15.cells.support.card ≤ c.cells.support.card+6:=by
    have a1:x15.cells.support.card ≤ x14.cells.support.card+1:=bankSpace _ _ _
    have a2:x14.cells.support.card ≤ c.cells.support.card+5:=foot13
    omega
  have v16_25:x15.cpu.mem 25=BitVec.ofNat w (A+5):=z14
  have v16_4:x15.cpu.mem 4=1:=r4
  let x16:=put x15 (loc .editIns+14) 25 (BitVec.ofNat w (A+6))
  have p16:L[loc .editIns+13]?=some (.core (.add 25 25 4)):=atLabel .editIns 13 (by change 13<19;decide)
  have h16:bankRun L ω c 16=x16:=next h15 (addAt (ep:=loc .editIns+13) rfl p16 _ (by rw [v16_25,v16_4] <;> exact oneWord w (A+5)))
  have z16:x16.cpu.mem 25=BitVec.ofNat w (A+6):=rfl
  have v17_3:x16.cpu.mem 3=BitVec.ofNat w (n+1):=r3
  have v17_4:x16.cpu.mem 4=1:=r4
  let x17:=put x16 (loc .editIns+15) 24 (BitVec.ofNat w (n))
  have p17:L[loc .editIns+14]?=some (.core (.sub 24 3 4)):=atLabel .editIns 14 (by change 14<19;decide)
  have h17:bankRun L ω c 17=x17:=next h16 (subAt (ep:=loc .editIns+14) rfl p17 _ (by rw [v17_3,v17_4] <;> exact succMinusOne w n))
  have z17:x17.cpu.mem 24=BitVec.ofNat w (n):=rfl
  have v18_24:x17.cpu.mem 24=BitVec.ofNat w (n):=z17
  have v18_17:x17.cpu.mem 17=BitVec.ofNat w (pos):=r17
  let x18:=put x17 (loc .editIns+16) 24 (BitVec.ofNat w (n-pos))
  have p18:L[loc .editIns+15]?=some (.core (.sub 24 24 17)):=atLabel .editIns 15 (by change 15<19;decide)
  have h18:bankRun L ω c 18=x18:=next h17 (subAt (ep:=loc .editIns+15) rfl p18 _ (by rw [v18_24,v18_17] <;> exact subNat w n pos valid))
  have z18:x18.cpu.mem 24=BitVec.ofNat w (n-pos):=rfl
  have v19_25:x18.cpu.mem 25=BitVec.ofNat w (A+6):=z16
  have v19_24:x18.cpu.mem 24=BitVec.ofNat w (n-pos):=z18
  let x19:=store x18 (loc .editIns+17) 3 (A+6) (BitVec.ofNat w (n-pos))
  have p19:L[loc .editIns+16]?=some (.put 3 (.reg 25) 24):=atLabel .editIns 16 (by change 16<19;decide)
  have h19:bankRun L ω c 19=x19:=next h18 (storeAt (ep:=loc .editIns+16) rfl p19 (a:=(A+6)) (by rw [v19_25] <;> exact addr 6 (by decide)) _ v19_24)
  have foot19:x19.cells.support.card ≤ c.cells.support.card+7:=by
    have a1:x19.cells.support.card ≤ x18.cells.support.card+1:=bankSpace _ _ _
    have a2:x18.cells.support.card ≤ c.cells.support.card+6:=foot15
    omega
  have v20_85:x19.cpu.mem 85=BitVec.ofNat w (3):=r85
  have v20_5:x19.cpu.mem 5=0:=r5
  let x20:=put x19 (loc .editIns+18) 21 (BitVec.ofNat w (3))
  have p20:L[loc .editIns+17]?=some (.core (.add 21 85 5)):=atLabel .editIns 17 (by change 17<19;decide)
  have h20:bankRun L ω c 20=x20:=next h19 (addAt (ep:=loc .editIns+17) rfl p20 _ (by rw [v20_85,v20_5] <;> simp [oneWord]))
  have z20:x20.cpu.mem 21=BitVec.ofNat w (3):=rfl
  let x21:=go x20 (loc .pushEdit)
  have p21:L[loc .editIns+18]?=some (.core (.jmp (loc .pushEdit))):=atLabel .editIns 18 (by change 18<19;decide)
  have h21:bankRun L ω c 21=x21:=next h20 (jumpAt (ep:=loc .editIns+18) rfl p21)
  have v22_16:x21.cpu.mem 16=0:=r16
  have v22_5:x21.cpu.mem 5=0:=r5
  let x22:=put x21 (loc .pushEdit+1) 68 (0)
  have p22:L[loc .pushEdit+0]?=some (.core (.add 68 16 5)):=atLabel .pushEdit 0 (by change 0<10;decide)
  have h22:bankRun L ω c 22=x22:=next h21 (addAt (ep:=loc .pushEdit+0) rfl p22 _ (by rw [v22_16,v22_5] <;> simp [oneWord]))
  have z22:x22.cpu.mem 68=0:=rfl
  have v23_17:x22.cpu.mem 17=BitVec.ofNat w (pos):=r17
  have v23_5:x22.cpu.mem 5=0:=r5
  let x23:=put x22 (loc .pushEdit+2) 69 (BitVec.ofNat w (pos))
  have p23:L[loc .pushEdit+1]?=some (.core (.add 69 17 5)):=atLabel .pushEdit 1 (by change 1<10;decide)
  have h23:bankRun L ω c 23=x23:=next h22 (addAt (ep:=loc .pushEdit+1) rfl p23 _ (by rw [v23_17,v23_5] <;> simp [oneWord]))
  have z23:x23.cpu.mem 69=BitVec.ofNat w (pos):=rfl
  have v24_18:x23.cpu.mem 18=BitVec.ofNat w (letter):=r18
  have v24_5:x23.cpu.mem 5=0:=r5
  let x24:=put x23 (loc .pushEdit+3) 70 (BitVec.ofNat w (letter))
  have p24:L[loc .pushEdit+2]?=some (.core (.add 70 18 5)):=atLabel .pushEdit 2 (by change 2<10;decide)
  have h24:bankRun L ω c 24=x24:=next h23 (addAt (ep:=loc .pushEdit+2) rfl p24 _ (by rw [v24_18,v24_5] <;> simp [oneWord]))
  have z24:x24.cpu.mem 70=BitVec.ofNat w (letter):=rfl
  have v25_65:x24.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have v25_68:x24.cpu.mem 68=0:=z22
  let x25:=store x24 (loc .pushEdit+4) 4 (tail) (0)
  have p25:L[loc .pushEdit+3]?=some (.put 4 (.reg 65) 68):=atLabel .pushEdit 3 (by change 3<10;decide)
  have h25:bankRun L ω c 25=x25:=next h24 (storeAt (ep:=loc .pushEdit+3) rfl p25 (a:=(tail)) (by rw [v25_65] <;> exact tAddr) _ v25_68)
  have foot25:x25.cells.support.card ≤ c.cells.support.card+8:=by
    have a1:x25.cells.support.card ≤ x24.cells.support.card+1:=bankSpace _ _ _
    have a2:x24.cells.support.card ≤ c.cells.support.card+7:=foot19
    omega
  have v26_65:x25.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have v26_69:x25.cpu.mem 69=BitVec.ofNat w (pos):=z23
  let x26:=store x25 (loc .pushEdit+5) 5 (tail) (BitVec.ofNat w (pos))
  have p26:L[loc .pushEdit+4]?=some (.put 5 (.reg 65) 69):=atLabel .pushEdit 4 (by change 4<10;decide)
  have h26:bankRun L ω c 26=x26:=next h25 (storeAt (ep:=loc .pushEdit+4) rfl p26 (a:=(tail)) (by rw [v26_65] <;> exact tAddr) _ v26_69)
  have foot26:x26.cells.support.card ≤ c.cells.support.card+9:=by
    have a1:x26.cells.support.card ≤ x25.cells.support.card+1:=bankSpace _ _ _
    have a2:x25.cells.support.card ≤ c.cells.support.card+8:=foot25
    omega
  have v27_65:x26.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have v27_70:x26.cpu.mem 70=BitVec.ofNat w (letter):=z24
  let x27:=store x26 (loc .pushEdit+6) 6 (tail) (BitVec.ofNat w (letter))
  have p27:L[loc .pushEdit+5]?=some (.put 6 (.reg 65) 70):=atLabel .pushEdit 5 (by change 5<10;decide)
  have h27:bankRun L ω c 27=x27:=next h26 (storeAt (ep:=loc .pushEdit+5) rfl p27 (a:=(tail)) (by rw [v27_65] <;> exact tAddr) _ v27_70)
  have foot27:x27.cells.support.card ≤ c.cells.support.card+10:=by
    have a1:x27.cells.support.card ≤ x26.cells.support.card+1:=bankSpace _ _ _
    have a2:x26.cells.support.card ≤ c.cells.support.card+9:=foot26
    omega
  have v28_65:x27.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have v28_66:x27.cpu.mem 66=1:=r66
  let x28:=put x27 (loc .pushEdit+7) 65 (BitVec.ofNat w (tail+1))
  have p28:L[loc .pushEdit+6]?=some (.core (.add 65 65 66)):=atLabel .pushEdit 6 (by change 6<10;decide)
  have h28:bankRun L ω c 28=x28:=next h27 (addAt (ep:=loc .pushEdit+6) rfl p28 _ (by rw [v28_65,v28_66] <;> exact oneWord w tail))
  have z28:x28.cpu.mem 65=BitVec.ofNat w (tail+1):=rfl
  have v29_96:x28.cpu.mem 96=BitVec.ofNat w (count):=r96
  have v29_4:x28.cpu.mem 4=1:=r4
  let x29:=put x28 (loc .pushEdit+8) 96 (BitVec.ofNat w (count+1))
  have p29:L[loc .pushEdit+7]?=some (.core (.add 96 96 4)):=atLabel .pushEdit 7 (by change 7<10;decide)
  have h29:bankRun L ω c 29=x29:=next h28 (addAt (ep:=loc .pushEdit+7) rfl p29 _ (by rw [v29_96,v29_4] <;> exact oneWord w count))
  have z29:x29.cpu.mem 96=BitVec.ofNat w (count+1):=rfl
  have v30_5:x29.cpu.mem 5=0:=r5
  let x30:=put x29 (loc .pushEdit+9) 20 (0)
  have p30:L[loc .pushEdit+8]?=some (.core (.add 20 5 5)):=atLabel .pushEdit 8 (by change 8<10;decide)
  have h30:bankRun L ω c 30=x30:=next h29 (addAt (ep:=loc .pushEdit+8) rfl p30 _ (by rw [v30_5] <;> simp [oneWord]))
  have z30:x30.cpu.mem 20=0:=rfl
  let x31:=go x30 (loc .runLive)
  have p31:L[loc .pushEdit+9]?=some (.core (.jmp (loc .runLive))):=atLabel .pushEdit 9 (by change 9<10;decide)
  have h31:bankRun L ω c 31=x31:=next h30 (jumpAt (ep:=loc .pushEdit+9) rfl p31)
  have end16:x31.cpu.mem 16=0:=r16
  have end17:x31.cpu.mem 17=BitVec.ofNat w (pos):=r17
  have end18:x31.cpu.mem 18=BitVec.ofNat w (letter):=r18
  have end20:x31.cpu.mem 20=0:=z30
  have end21:x31.cpu.mem 21=BitVec.ofNat w (3):=z20
  have end65:x31.cpu.mem 65=BitVec.ofNat w (tail+1):=z28
  have end96:x31.cpu.mem 96=BitVec.ofNat w (count+1):=z29
  refine ⟨31,by decide,?_⟩
  dsimp only
  rw [h31]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [after,cells,words,edited,plan,TextScan.ofOp,TextScan.words,TextScan.value,scanTag,queueWrite,List.zipIdx,Nat.min_eq_left valid,valid,x31,x30,x29,x28,x27,x26,x25,x24,x23,x22,x21,x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,A,snapshotBank,queueBank]
  · intro s
    refine ⟨by simp [header,Op.words],?_,?_,?_,?_⟩
    · simpa [header,Op.words] using end21
    · change x31.cpu.mem 20 = BitVec.ofNat w c.cpu.input.length;simpa [input] using end20
    · intro j hj;simp [header,Op.words] at hj;interval_cases j
      · simpa [header,Op.words] using end16
      · simpa [header,Op.words] using end17
      · simpa [header,Op.words] using end18
    · change _=header++c.cpu.input;simp [header,Op.words,feed,input]
  · simpa [edited] using end96
  · simpa [edited] using end65
  · intro i hi
    change i ∉ ({24,25,20,21,96,65,68,69,70}:Finset ℕ) at hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    obtain ⟨n24,n25,n20,n21,n96,n65,n68,n69,n70⟩:=hi
    simp [x31,x30,x29,x28,x27,x26,x25,x24,x23,x22,x21,x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,n24,n25,n20,n21,n96,n65,n68,n69,n70]
  · apply noEarly L ω c
    intro block
    obtain ⟨⟨j,err⟩,_⟩:=block
    rw [h31] at err;exact nonRead j err
  · intro i hi;interval_cases i
    · change c.cells.support.card ≤ c.cells.support.card+10;omega
    · rw [h1];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h2];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h3];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h4];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h5];exact foot5.trans (Nat.add_le_add_left (by decide : 1 ≤ 10) _)
    · rw [h6];exact foot5.trans (Nat.add_le_add_left (by decide : 1 ≤ 10) _)
    · rw [h7];exact foot7.trans (Nat.add_le_add_left (by decide : 2 ≤ 10) _)
    · rw [h8];exact foot7.trans (Nat.add_le_add_left (by decide : 2 ≤ 10) _)
    · rw [h9];exact foot9.trans (Nat.add_le_add_left (by decide : 3 ≤ 10) _)
    · rw [h10];exact foot9.trans (Nat.add_le_add_left (by decide : 3 ≤ 10) _)
    · rw [h11];exact foot11.trans (Nat.add_le_add_left (by decide : 4 ≤ 10) _)
    · rw [h12];exact foot11.trans (Nat.add_le_add_left (by decide : 4 ≤ 10) _)
    · rw [h13];exact foot13.trans (Nat.add_le_add_left (by decide : 5 ≤ 10) _)
    · rw [h14];exact foot13.trans (Nat.add_le_add_left (by decide : 5 ≤ 10) _)
    · rw [h15];exact foot15.trans (Nat.add_le_add_left (by decide : 6 ≤ 10) _)
    · rw [h16];exact foot15.trans (Nat.add_le_add_left (by decide : 6 ≤ 10) _)
    · rw [h17];exact foot15.trans (Nat.add_le_add_left (by decide : 6 ≤ 10) _)
    · rw [h18];exact foot15.trans (Nat.add_le_add_left (by decide : 6 ≤ 10) _)
    · rw [h19];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h20];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h21];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h22];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h23];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h24];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h25];exact foot25.trans (Nat.add_le_add_left (by decide : 8 ≤ 10) _)
    · rw [h26];exact foot26.trans (Nat.add_le_add_left (by decide : 9 ≤ 10) _)
    · rw [h27];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)
    · rw [h28];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)
    · rw [h29];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)
    · rw [h30];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)
    · rw [h31];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)

private theorem stage_del (R : Program) (cap initSteps : ℕ) (L : BankProgram) (loc : Label→ℕ)
    (atLabel : ∀ (l : Label) (j : ℕ), j<(block R cap initSteps loc l).length →
      L[loc l+j]?=(block R cap initSteps loc l)[j]?) :
    ∀ (w : ℕ) (ω : ℕ→BitVec w) (c : BankConfig w) (pos : ℕ) (n base count tail : ℕ),
      IngressParsed c (.del pos : Op) (loc .edit) (loc .query) → c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength n (.del pos : Op)) →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
      c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w count →
      c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
      1 < 2^(w-1) → base+7*count+7 < 2^w → tail+1 < 2^w →
      (∀ i x,(.del pos : Op)=.ins i x → i≤n) → (∀ i,(.del pos : Op)=.del i → i<n) →
      let edited:=match (.del pos : Op) with | .qry _ _=>false | _=>true;
      let header:=match (.del pos : Op) with | .qry k pat=>[2+k.code,pat.length] | _=>(.del pos : Op).words;
      let plan:=TextScan.ofOp n (.del pos : Op);let words:=if edited then plan.length::TextScan.words plan else [];
      let cells:=words.zipIdx.foldl (fun (f : (ℕ×ℕ)→₀BitVec w) item=>
        f.update (snapshotBank,base+7*count+item.2) (BitVec.ofNat w item.1)) c.cells;
      let after:=match (.del pos : Op) with
        | .ins i x=>queueWrite cells queueBank tail ⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩
        | .del i=>queueWrite cells queueBank tail ⟨1,BitVec.ofNat w i,0⟩
        | .qry _ _=>cells;
      ∃ steps, steps ≤ 40 ∧ let d:=bankRun L ω c steps;
        d.cpu.pc=loc .runLive ∧ d.cells=after ∧ d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧
        d.cpu.coinPos=c.cpu.coinPos ∧ (∀ s : Config w,JobInput d (feed s (.del pos : Op).words) header) ∧
        d.cpu.mem Reg.openCount=BitVec.ofNat w (count+edited.toNat) ∧ d.cpu.mem Reg.tail=BitVec.ofNat w (tail+edited.toNat) ∧
        (∀ i, i∉({Reg.tmp,Reg.ptr,Reg.rawLeft,Reg.headerLeft,Reg.openCount,Reg.tail,
           Reg.queueBase+4,Reg.queueBase+5,Reg.queueBase+6}:Finset ℕ) → d.cpu.mem i=c.cpu.mem i) ∧
        (∀ j ≤ steps, ¬ BankCompleted L (bankRun L ω c j)) ∧ ∀ j ≤ steps,
          (bankRun L ω c j).cells.support.card ≤ c.cells.support.card+10 := by
  intro w ω c pos n base count tail pp r3 r4 r5 r84 r85 r87 r93 r96 r65 r66 sign wide tailWide validIns validDel
    edited header plan words cells after
  let A:=base+7*count
  have nonRead (j : ℕ) : L[loc .runLive]?≠some (.core (.read j)) := by
    have op:=atLabel .runLive 0 (by change 0<5;decide)
    change L[loc .runLive+0]?=some (.core (.sub Reg.tmp Reg.live Reg.one)) at op
    change L[loc .runLive]?=some (.core (.sub Reg.tmp Reg.live Reg.one)) at op
    rw [op];intro h;cases h
  have addr (j : ℕ) (hj:j≤7) : (BitVec.ofNat w (A+j)).toNat=A+j :=word (by dsimp [A];omega)
  have tAddr:(BitVec.ofNat w tail).toNat=tail:=word (by omega)
  have neg : ((0:BitVec w)-1).msb=true := by
    change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true;rw [smallDiff _ _ (by omega) sign];decide
  change c.cpu.mem 4=1 at r4
  change c.cpu.mem 5=0 at r5
  change c.cpu.mem 84=BitVec.ofNat w 2 at r84
  change c.cpu.mem 85=BitVec.ofNat w 3 at r85
  change c.cpu.mem 87=BitVec.ofNat w 7 at r87
  change c.cpu.mem 93=BitVec.ofNat w base at r93
  change c.cpu.mem 96=BitVec.ofNat w count at r96
  change c.cpu.mem 65=BitVec.ofNat w tail at r65
  change c.cpu.mem 66=1 at r66
  obtain ⟨hp,input,r16,r17,r18⟩:=pp
  have valid:pos < n:=validDel pos rfl
  change c.cpu.mem 3=BitVec.ofNat w (if pos<n then n-1 else n) at r3
  rw [if_pos valid] at r3
  change c.cpu.mem 16=1 at r16
  change c.cpu.mem 17=BitVec.ofNat w (pos) at r17
  change c.cpu.mem 18=0 at r18
  have v1_16:c.cpu.mem 16=1:=r16
  have v1_4:c.cpu.mem 4=1:=r4
  let x1:=put c (loc .edit+1) 24 (0)
  have p1:L[loc .edit+0]?=some (.core (.sub 24 16 4)):=atLabel .edit 0 (by change 0<3;decide)
  have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (subAt (ep:=loc .edit+0) hp p1 _ (by rw [v1_16,v1_4] <;> simp))
  have z1:x1.cpu.mem 24=0:=rfl
  have v2_24:x1.cpu.mem 24=0:=z1
  let x2:=go x1 (loc .edit+2)
  have p2:L[loc .edit+1]?=some (.core (.bltz 24 (loc .editIns))):=atLabel .edit 1 (by change 1<3;decide)
  have h2:bankRun L ω c 2=x2:=next h1 (branchAt (ep:=loc .edit+1) rfl p2 false (by rw [v2_24] <;> simp))
  let x3:=go x2 (loc .editDel)
  have p3:L[loc .edit+2]?=some (.core (.jmp (loc .editDel))):=atLabel .edit 2 (by change 2<3;decide)
  have h3:bankRun L ω c 3=x3:=next h2 (jumpAt (ep:=loc .edit+2) rfl p3)
  have v4_96:x3.cpu.mem 96=BitVec.ofNat w (count):=r96
  have v4_87:x3.cpu.mem 87=BitVec.ofNat w (7):=r87
  let x4:=put x3 (loc .editDel+1) 25 (BitVec.ofNat w (7*count))
  have p4:L[loc .editDel+0]?=some (.core (.mul 25 96 87)):=atLabel .editDel 0 (by change 0<18;decide)
  have h4:bankRun L ω c 4=x4:=next h3 (mulAt (ep:=loc .editDel+0) rfl p4 _ (by rw [v4_96,v4_87] <;> rw [←BitVec.ofNat_mul,Nat.mul_comm]))
  have z4:x4.cpu.mem 25=BitVec.ofNat w (7*count):=rfl
  have v5_25:x4.cpu.mem 25=BitVec.ofNat w (7*count):=z4
  have v5_93:x4.cpu.mem 93=BitVec.ofNat w (base):=r93
  let x5:=put x4 (loc .editDel+2) 25 (BitVec.ofNat w (A+0))
  have p5:L[loc .editDel+1]?=some (.core (.add 25 25 93)):=atLabel .editDel 1 (by change 1<18;decide)
  have h5:bankRun L ω c 5=x5:=next h4 (addAt (ep:=loc .editDel+1) rfl p5 _ (by rw [v5_25,v5_93] <;> rw [←BitVec.ofNat_add];congr 1;dsimp [A];omega))
  have z5:x5.cpu.mem 25=BitVec.ofNat w (A+0):=rfl
  have v6_25:x5.cpu.mem 25=BitVec.ofNat w (A+0):=z5
  have v6_85:x5.cpu.mem 85=BitVec.ofNat w (3):=r85
  let x6:=store x5 (loc .editDel+3) 3 (A+0) (BitVec.ofNat w (3))
  have p6:L[loc .editDel+2]?=some (.put 3 (.reg 25) 85):=atLabel .editDel 2 (by change 2<18;decide)
  have h6:bankRun L ω c 6=x6:=next h5 (storeAt (ep:=loc .editDel+2) rfl p6 (a:=(A+0)) (by rw [v6_25] <;> exact addr 0 (by decide)) _ v6_85)
  have foot6:x6.cells.support.card ≤ c.cells.support.card+1:=by
    have a1:x6.cells.support.card ≤ x5.cells.support.card+1:=bankSpace _ _ _
    have a2:x5.cells.support.card ≤ c.cells.support.card+0:=le_rfl
    omega
  have v7_25:x6.cpu.mem 25=BitVec.ofNat w (A+0):=z5
  have v7_4:x6.cpu.mem 4=1:=r4
  let x7:=put x6 (loc .editDel+4) 25 (BitVec.ofNat w (A+1))
  have p7:L[loc .editDel+3]?=some (.core (.add 25 25 4)):=atLabel .editDel 3 (by change 3<18;decide)
  have h7:bankRun L ω c 7=x7:=next h6 (addAt (ep:=loc .editDel+3) rfl p7 _ (by rw [v7_25,v7_4] <;> exact oneWord w (A+0)))
  have z7:x7.cpu.mem 25=BitVec.ofNat w (A+1):=rfl
  have v8_25:x7.cpu.mem 25=BitVec.ofNat w (A+1):=z7
  have v8_84:x7.cpu.mem 84=BitVec.ofNat w (2):=r84
  let x8:=store x7 (loc .editDel+5) 3 (A+1) (BitVec.ofNat w (2))
  have p8:L[loc .editDel+4]?=some (.put 3 (.reg 25) 84):=atLabel .editDel 4 (by change 4<18;decide)
  have h8:bankRun L ω c 8=x8:=next h7 (storeAt (ep:=loc .editDel+4) rfl p8 (a:=(A+1)) (by rw [v8_25] <;> exact addr 1 (by decide)) _ v8_84)
  have foot8:x8.cells.support.card ≤ c.cells.support.card+2:=by
    have a1:x8.cells.support.card ≤ x7.cells.support.card+1:=bankSpace _ _ _
    have a2:x7.cells.support.card ≤ c.cells.support.card+1:=foot6
    omega
  have v9_25:x8.cpu.mem 25=BitVec.ofNat w (A+1):=z7
  have v9_4:x8.cpu.mem 4=1:=r4
  let x9:=put x8 (loc .editDel+6) 25 (BitVec.ofNat w (A+2))
  have p9:L[loc .editDel+5]?=some (.core (.add 25 25 4)):=atLabel .editDel 5 (by change 5<18;decide)
  have h9:bankRun L ω c 9=x9:=next h8 (addAt (ep:=loc .editDel+5) rfl p9 _ (by rw [v9_25,v9_4] <;> exact oneWord w (A+1)))
  have z9:x9.cpu.mem 25=BitVec.ofNat w (A+2):=rfl
  have v10_25:x9.cpu.mem 25=BitVec.ofNat w (A+2):=z9
  have v10_17:x9.cpu.mem 17=BitVec.ofNat w (pos):=r17
  let x10:=store x9 (loc .editDel+7) 3 (A+2) (BitVec.ofNat w (pos))
  have p10:L[loc .editDel+6]?=some (.put 3 (.reg 25) 17):=atLabel .editDel 6 (by change 6<18;decide)
  have h10:bankRun L ω c 10=x10:=next h9 (storeAt (ep:=loc .editDel+6) rfl p10 (a:=(A+2)) (by rw [v10_25] <;> exact addr 2 (by decide)) _ v10_17)
  have foot10:x10.cells.support.card ≤ c.cells.support.card+3:=by
    have a1:x10.cells.support.card ≤ x9.cells.support.card+1:=bankSpace _ _ _
    have a2:x9.cells.support.card ≤ c.cells.support.card+2:=foot8
    omega
  have v11_25:x10.cpu.mem 25=BitVec.ofNat w (A+2):=z9
  have v11_4:x10.cpu.mem 4=1:=r4
  let x11:=put x10 (loc .editDel+8) 25 (BitVec.ofNat w (A+3))
  have p11:L[loc .editDel+7]?=some (.core (.add 25 25 4)):=atLabel .editDel 7 (by change 7<18;decide)
  have h11:bankRun L ω c 11=x11:=next h10 (addAt (ep:=loc .editDel+7) rfl p11 _ (by rw [v11_25,v11_4] <;> exact oneWord w (A+2)))
  have z11:x11.cpu.mem 25=BitVec.ofNat w (A+3):=rfl
  have v12_25:x11.cpu.mem 25=BitVec.ofNat w (A+3):=z11
  have v12_4:x11.cpu.mem 4=1:=r4
  let x12:=store x11 (loc .editDel+9) 3 (A+3) (1)
  have p12:L[loc .editDel+8]?=some (.put 3 (.reg 25) 4):=atLabel .editDel 8 (by change 8<18;decide)
  have h12:bankRun L ω c 12=x12:=next h11 (storeAt (ep:=loc .editDel+8) rfl p12 (a:=(A+3)) (by rw [v12_25] <;> exact addr 3 (by decide)) _ v12_4)
  have foot12:x12.cells.support.card ≤ c.cells.support.card+4:=by
    have a1:x12.cells.support.card ≤ x11.cells.support.card+1:=bankSpace _ _ _
    have a2:x11.cells.support.card ≤ c.cells.support.card+3:=foot10
    omega
  have v13_25:x12.cpu.mem 25=BitVec.ofNat w (A+3):=z11
  have v13_4:x12.cpu.mem 4=1:=r4
  let x13:=put x12 (loc .editDel+10) 25 (BitVec.ofNat w (A+4))
  have p13:L[loc .editDel+9]?=some (.core (.add 25 25 4)):=atLabel .editDel 9 (by change 9<18;decide)
  have h13:bankRun L ω c 13=x13:=next h12 (addAt (ep:=loc .editDel+9) rfl p13 _ (by rw [v13_25,v13_4] <;> exact oneWord w (A+3)))
  have z13:x13.cpu.mem 25=BitVec.ofNat w (A+4):=rfl
  have v14_25:x13.cpu.mem 25=BitVec.ofNat w (A+4):=z13
  have v14_4:x13.cpu.mem 4=1:=r4
  let x14:=store x13 (loc .editDel+11) 3 (A+4) (1)
  have p14:L[loc .editDel+10]?=some (.put 3 (.reg 25) 4):=atLabel .editDel 10 (by change 10<18;decide)
  have h14:bankRun L ω c 14=x14:=next h13 (storeAt (ep:=loc .editDel+10) rfl p14 (a:=(A+4)) (by rw [v14_25] <;> exact addr 4 (by decide)) _ v14_4)
  have foot14:x14.cells.support.card ≤ c.cells.support.card+5:=by
    have a1:x14.cells.support.card ≤ x13.cells.support.card+1:=bankSpace _ _ _
    have a2:x13.cells.support.card ≤ c.cells.support.card+4:=foot12
    omega
  have v15_25:x14.cpu.mem 25=BitVec.ofNat w (A+4):=z13
  have v15_4:x14.cpu.mem 4=1:=r4
  let x15:=put x14 (loc .editDel+12) 25 (BitVec.ofNat w (A+5))
  have p15:L[loc .editDel+11]?=some (.core (.add 25 25 4)):=atLabel .editDel 11 (by change 11<18;decide)
  have h15:bankRun L ω c 15=x15:=next h14 (addAt (ep:=loc .editDel+11) rfl p15 _ (by rw [v15_25,v15_4] <;> exact oneWord w (A+4)))
  have z15:x15.cpu.mem 25=BitVec.ofNat w (A+5):=rfl
  have v16_25:x15.cpu.mem 25=BitVec.ofNat w (A+5):=z15
  have v16_84:x15.cpu.mem 84=BitVec.ofNat w (2):=r84
  let x16:=store x15 (loc .editDel+13) 3 (A+5) (BitVec.ofNat w (2))
  have p16:L[loc .editDel+12]?=some (.put 3 (.reg 25) 84):=atLabel .editDel 12 (by change 12<18;decide)
  have h16:bankRun L ω c 16=x16:=next h15 (storeAt (ep:=loc .editDel+12) rfl p16 (a:=(A+5)) (by rw [v16_25] <;> exact addr 5 (by decide)) _ v16_84)
  have foot16:x16.cells.support.card ≤ c.cells.support.card+6:=by
    have a1:x16.cells.support.card ≤ x15.cells.support.card+1:=bankSpace _ _ _
    have a2:x15.cells.support.card ≤ c.cells.support.card+5:=foot14
    omega
  have v17_25:x16.cpu.mem 25=BitVec.ofNat w (A+5):=z15
  have v17_4:x16.cpu.mem 4=1:=r4
  let x17:=put x16 (loc .editDel+14) 25 (BitVec.ofNat w (A+6))
  have p17:L[loc .editDel+13]?=some (.core (.add 25 25 4)):=atLabel .editDel 13 (by change 13<18;decide)
  have h17:bankRun L ω c 17=x17:=next h16 (addAt (ep:=loc .editDel+13) rfl p17 _ (by rw [v17_25,v17_4] <;> exact oneWord w (A+5)))
  have z17:x17.cpu.mem 25=BitVec.ofNat w (A+6):=rfl
  have v18_3:x17.cpu.mem 3=BitVec.ofNat w (n-1):=r3
  have v18_17:x17.cpu.mem 17=BitVec.ofNat w (pos):=r17
  let x18:=put x17 (loc .editDel+15) 24 (BitVec.ofNat w (n-pos-1))
  have p18:L[loc .editDel+14]?=some (.core (.sub 24 3 17)):=atLabel .editDel 14 (by change 14<18;decide)
  have h18:bankRun L ω c 18=x18:=next h17 (subAt (ep:=loc .editDel+14) rfl p18 _ (by rw [v18_3,v18_17] <;> exact deletionSuffix w n pos valid))
  have z18:x18.cpu.mem 24=BitVec.ofNat w (n-pos-1):=rfl
  have v19_25:x18.cpu.mem 25=BitVec.ofNat w (A+6):=z17
  have v19_24:x18.cpu.mem 24=BitVec.ofNat w (n-pos-1):=z18
  let x19:=store x18 (loc .editDel+16) 3 (A+6) (BitVec.ofNat w (n-pos-1))
  have p19:L[loc .editDel+15]?=some (.put 3 (.reg 25) 24):=atLabel .editDel 15 (by change 15<18;decide)
  have h19:bankRun L ω c 19=x19:=next h18 (storeAt (ep:=loc .editDel+15) rfl p19 (a:=(A+6)) (by rw [v19_25] <;> exact addr 6 (by decide)) _ v19_24)
  have foot19:x19.cells.support.card ≤ c.cells.support.card+7:=by
    have a1:x19.cells.support.card ≤ x18.cells.support.card+1:=bankSpace _ _ _
    have a2:x18.cells.support.card ≤ c.cells.support.card+6:=foot16
    omega
  have v20_84:x19.cpu.mem 84=BitVec.ofNat w (2):=r84
  have v20_5:x19.cpu.mem 5=0:=r5
  let x20:=put x19 (loc .editDel+17) 21 (BitVec.ofNat w (2))
  have p20:L[loc .editDel+16]?=some (.core (.add 21 84 5)):=atLabel .editDel 16 (by change 16<18;decide)
  have h20:bankRun L ω c 20=x20:=next h19 (addAt (ep:=loc .editDel+16) rfl p20 _ (by rw [v20_84,v20_5] <;> simp [oneWord]))
  have z20:x20.cpu.mem 21=BitVec.ofNat w (2):=rfl
  let x21:=go x20 (loc .pushEdit)
  have p21:L[loc .editDel+17]?=some (.core (.jmp (loc .pushEdit))):=atLabel .editDel 17 (by change 17<18;decide)
  have h21:bankRun L ω c 21=x21:=next h20 (jumpAt (ep:=loc .editDel+17) rfl p21)
  have v22_16:x21.cpu.mem 16=1:=r16
  have v22_5:x21.cpu.mem 5=0:=r5
  let x22:=put x21 (loc .pushEdit+1) 68 (1)
  have p22:L[loc .pushEdit+0]?=some (.core (.add 68 16 5)):=atLabel .pushEdit 0 (by change 0<10;decide)
  have h22:bankRun L ω c 22=x22:=next h21 (addAt (ep:=loc .pushEdit+0) rfl p22 _ (by rw [v22_16,v22_5] <;> simp [oneWord]))
  have z22:x22.cpu.mem 68=1:=rfl
  have v23_17:x22.cpu.mem 17=BitVec.ofNat w (pos):=r17
  have v23_5:x22.cpu.mem 5=0:=r5
  let x23:=put x22 (loc .pushEdit+2) 69 (BitVec.ofNat w (pos))
  have p23:L[loc .pushEdit+1]?=some (.core (.add 69 17 5)):=atLabel .pushEdit 1 (by change 1<10;decide)
  have h23:bankRun L ω c 23=x23:=next h22 (addAt (ep:=loc .pushEdit+1) rfl p23 _ (by rw [v23_17,v23_5] <;> simp [oneWord]))
  have z23:x23.cpu.mem 69=BitVec.ofNat w (pos):=rfl
  have v24_18:x23.cpu.mem 18=0:=r18
  have v24_5:x23.cpu.mem 5=0:=r5
  let x24:=put x23 (loc .pushEdit+3) 70 (0)
  have p24:L[loc .pushEdit+2]?=some (.core (.add 70 18 5)):=atLabel .pushEdit 2 (by change 2<10;decide)
  have h24:bankRun L ω c 24=x24:=next h23 (addAt (ep:=loc .pushEdit+2) rfl p24 _ (by rw [v24_18,v24_5] <;> simp [oneWord]))
  have z24:x24.cpu.mem 70=0:=rfl
  have v25_65:x24.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have v25_68:x24.cpu.mem 68=1:=z22
  let x25:=store x24 (loc .pushEdit+4) 4 (tail) (1)
  have p25:L[loc .pushEdit+3]?=some (.put 4 (.reg 65) 68):=atLabel .pushEdit 3 (by change 3<10;decide)
  have h25:bankRun L ω c 25=x25:=next h24 (storeAt (ep:=loc .pushEdit+3) rfl p25 (a:=(tail)) (by rw [v25_65] <;> exact tAddr) _ v25_68)
  have foot25:x25.cells.support.card ≤ c.cells.support.card+8:=by
    have a1:x25.cells.support.card ≤ x24.cells.support.card+1:=bankSpace _ _ _
    have a2:x24.cells.support.card ≤ c.cells.support.card+7:=foot19
    omega
  have v26_65:x25.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have v26_69:x25.cpu.mem 69=BitVec.ofNat w (pos):=z23
  let x26:=store x25 (loc .pushEdit+5) 5 (tail) (BitVec.ofNat w (pos))
  have p26:L[loc .pushEdit+4]?=some (.put 5 (.reg 65) 69):=atLabel .pushEdit 4 (by change 4<10;decide)
  have h26:bankRun L ω c 26=x26:=next h25 (storeAt (ep:=loc .pushEdit+4) rfl p26 (a:=(tail)) (by rw [v26_65] <;> exact tAddr) _ v26_69)
  have foot26:x26.cells.support.card ≤ c.cells.support.card+9:=by
    have a1:x26.cells.support.card ≤ x25.cells.support.card+1:=bankSpace _ _ _
    have a2:x25.cells.support.card ≤ c.cells.support.card+8:=foot25
    omega
  have v27_65:x26.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have v27_70:x26.cpu.mem 70=0:=z24
  let x27:=store x26 (loc .pushEdit+6) 6 (tail) (0)
  have p27:L[loc .pushEdit+5]?=some (.put 6 (.reg 65) 70):=atLabel .pushEdit 5 (by change 5<10;decide)
  have h27:bankRun L ω c 27=x27:=next h26 (storeAt (ep:=loc .pushEdit+5) rfl p27 (a:=(tail)) (by rw [v27_65] <;> exact tAddr) _ v27_70)
  have foot27:x27.cells.support.card ≤ c.cells.support.card+10:=by
    have a1:x27.cells.support.card ≤ x26.cells.support.card+1:=bankSpace _ _ _
    have a2:x26.cells.support.card ≤ c.cells.support.card+9:=foot26
    omega
  have v28_65:x27.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have v28_66:x27.cpu.mem 66=1:=r66
  let x28:=put x27 (loc .pushEdit+7) 65 (BitVec.ofNat w (tail+1))
  have p28:L[loc .pushEdit+6]?=some (.core (.add 65 65 66)):=atLabel .pushEdit 6 (by change 6<10;decide)
  have h28:bankRun L ω c 28=x28:=next h27 (addAt (ep:=loc .pushEdit+6) rfl p28 _ (by rw [v28_65,v28_66] <;> exact oneWord w tail))
  have z28:x28.cpu.mem 65=BitVec.ofNat w (tail+1):=rfl
  have v29_96:x28.cpu.mem 96=BitVec.ofNat w (count):=r96
  have v29_4:x28.cpu.mem 4=1:=r4
  let x29:=put x28 (loc .pushEdit+8) 96 (BitVec.ofNat w (count+1))
  have p29:L[loc .pushEdit+7]?=some (.core (.add 96 96 4)):=atLabel .pushEdit 7 (by change 7<10;decide)
  have h29:bankRun L ω c 29=x29:=next h28 (addAt (ep:=loc .pushEdit+7) rfl p29 _ (by rw [v29_96,v29_4] <;> exact oneWord w count))
  have z29:x29.cpu.mem 96=BitVec.ofNat w (count+1):=rfl
  have v30_5:x29.cpu.mem 5=0:=r5
  let x30:=put x29 (loc .pushEdit+9) 20 (0)
  have p30:L[loc .pushEdit+8]?=some (.core (.add 20 5 5)):=atLabel .pushEdit 8 (by change 8<10;decide)
  have h30:bankRun L ω c 30=x30:=next h29 (addAt (ep:=loc .pushEdit+8) rfl p30 _ (by rw [v30_5] <;> simp [oneWord]))
  have z30:x30.cpu.mem 20=0:=rfl
  let x31:=go x30 (loc .runLive)
  have p31:L[loc .pushEdit+9]?=some (.core (.jmp (loc .runLive))):=atLabel .pushEdit 9 (by change 9<10;decide)
  have h31:bankRun L ω c 31=x31:=next h30 (jumpAt (ep:=loc .pushEdit+9) rfl p31)
  have end16:x31.cpu.mem 16=1:=r16
  have end17:x31.cpu.mem 17=BitVec.ofNat w (pos):=r17
  have end18:x31.cpu.mem 18=0:=r18
  have end20:x31.cpu.mem 20=0:=z30
  have end21:x31.cpu.mem 21=BitVec.ofNat w (2):=z20
  have end65:x31.cpu.mem 65=BitVec.ofNat w (tail+1):=z28
  have end96:x31.cpu.mem 96=BitVec.ofNat w (count+1):=z29
  refine ⟨31,by decide,?_⟩
  dsimp only
  rw [h31]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [after,cells,words,edited,plan,TextScan.ofOp,TextScan.words,TextScan.value,scanTag,queueWrite,List.zipIdx,Nat.min_eq_left valid,valid,x31,x30,x29,x28,x27,x26,x25,x24,x23,x22,x21,x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,A,snapshotBank,queueBank]
  · intro s
    refine ⟨by simp [header,Op.words],?_,?_,?_,?_⟩
    · simpa [header,Op.words] using end21
    · change x31.cpu.mem 20 = BitVec.ofNat w c.cpu.input.length;simpa [input] using end20
    · intro j hj;simp [header,Op.words] at hj;interval_cases j
      · simpa [header,Op.words] using end16
      · simpa [header,Op.words] using end17
    · change _=header++c.cpu.input;simp [header,Op.words,feed,input]
  · simpa [edited] using end96
  · simpa [edited] using end65
  · intro i hi
    change i ∉ ({24,25,20,21,96,65,68,69,70}:Finset ℕ) at hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    obtain ⟨n24,n25,n20,n21,n96,n65,n68,n69,n70⟩:=hi
    simp [x31,x30,x29,x28,x27,x26,x25,x24,x23,x22,x21,x20,x19,x18,x17,x16,x15,x14,x13,x12,x11,x10,x9,x8,x7,x6,x5,x4,x3,x2,x1,n24,n25,n20,n21,n96,n65,n68,n69,n70]
  · apply noEarly L ω c
    intro block
    obtain ⟨⟨j,err⟩,_⟩:=block
    rw [h31] at err;exact nonRead j err
  · intro i hi;interval_cases i
    · change c.cells.support.card ≤ c.cells.support.card+10;omega
    · rw [h1];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h2];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h3];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h4];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h5];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h6];exact foot6.trans (Nat.add_le_add_left (by decide : 1 ≤ 10) _)
    · rw [h7];exact foot6.trans (Nat.add_le_add_left (by decide : 1 ≤ 10) _)
    · rw [h8];exact foot8.trans (Nat.add_le_add_left (by decide : 2 ≤ 10) _)
    · rw [h9];exact foot8.trans (Nat.add_le_add_left (by decide : 2 ≤ 10) _)
    · rw [h10];exact foot10.trans (Nat.add_le_add_left (by decide : 3 ≤ 10) _)
    · rw [h11];exact foot10.trans (Nat.add_le_add_left (by decide : 3 ≤ 10) _)
    · rw [h12];exact foot12.trans (Nat.add_le_add_left (by decide : 4 ≤ 10) _)
    · rw [h13];exact foot12.trans (Nat.add_le_add_left (by decide : 4 ≤ 10) _)
    · rw [h14];exact foot14.trans (Nat.add_le_add_left (by decide : 5 ≤ 10) _)
    · rw [h15];exact foot14.trans (Nat.add_le_add_left (by decide : 5 ≤ 10) _)
    · rw [h16];exact foot16.trans (Nat.add_le_add_left (by decide : 6 ≤ 10) _)
    · rw [h17];exact foot16.trans (Nat.add_le_add_left (by decide : 6 ≤ 10) _)
    · rw [h18];exact foot16.trans (Nat.add_le_add_left (by decide : 6 ≤ 10) _)
    · rw [h19];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h20];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h21];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h22];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h23];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h24];exact foot19.trans (Nat.add_le_add_left (by decide : 7 ≤ 10) _)
    · rw [h25];exact foot25.trans (Nat.add_le_add_left (by decide : 8 ≤ 10) _)
    · rw [h26];exact foot26.trans (Nat.add_le_add_left (by decide : 9 ≤ 10) _)
    · rw [h27];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)
    · rw [h28];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)
    · rw [h29];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)
    · rw [h30];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)
    · rw [h31];exact foot27.trans (Nat.add_le_add_left (by decide : 10 ≤ 10) _)

private theorem stage_qry (R : Program) (cap initSteps : ℕ) (L : BankProgram) (loc : Label→ℕ)
    (atLabel : ∀ (l : Label) (j : ℕ), j<(block R cap initSteps loc l).length →
      L[loc l+j]?=(block R cap initSteps loc l)[j]?) :
    ∀ (w : ℕ) (ω : ℕ→BitVec w) (c : BankConfig w) (q : QKind) (pat : List ℕ) (n base count tail : ℕ),
      IngressParsed c (.qry q pat : Op) (loc .edit) (loc .query) → c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength n (.qry q pat : Op)) →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
      c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w count →
      c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
      1 < 2^(w-1) → base+7*count+7 < 2^w → tail+1 < 2^w →
      (∀ i x,(.qry q pat : Op)=.ins i x → i≤n) → (∀ i,(.qry q pat : Op)=.del i → i<n) →
      let edited:=match (.qry q pat : Op) with | .qry _ _=>false | _=>true;
      let header:=match (.qry q pat : Op) with | .qry k pat=>[2+k.code,pat.length] | _=>(.qry q pat : Op).words;
      let plan:=TextScan.ofOp n (.qry q pat : Op);let words:=if edited then plan.length::TextScan.words plan else [];
      let cells:=words.zipIdx.foldl (fun (f : (ℕ×ℕ)→₀BitVec w) item=>
        f.update (snapshotBank,base+7*count+item.2) (BitVec.ofNat w item.1)) c.cells;
      let after:=match (.qry q pat : Op) with
        | .ins i x=>queueWrite cells queueBank tail ⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩
        | .del i=>queueWrite cells queueBank tail ⟨1,BitVec.ofNat w i,0⟩
        | .qry _ _=>cells;
      ∃ steps, steps ≤ 40 ∧ let d:=bankRun L ω c steps;
        d.cpu.pc=loc .runLive ∧ d.cells=after ∧ d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧
        d.cpu.coinPos=c.cpu.coinPos ∧ (∀ s : Config w,JobInput d (feed s (.qry q pat : Op).words) header) ∧
        d.cpu.mem Reg.openCount=BitVec.ofNat w (count+edited.toNat) ∧ d.cpu.mem Reg.tail=BitVec.ofNat w (tail+edited.toNat) ∧
        (∀ i, i∉({Reg.tmp,Reg.ptr,Reg.rawLeft,Reg.headerLeft,Reg.openCount,Reg.tail,
           Reg.queueBase+4,Reg.queueBase+5,Reg.queueBase+6}:Finset ℕ) → d.cpu.mem i=c.cpu.mem i) ∧
        (∀ j ≤ steps, ¬ BankCompleted L (bankRun L ω c j)) ∧ ∀ j ≤ steps,
          (bankRun L ω c j).cells.support.card ≤ c.cells.support.card+10 := by
  intro w ω c q pat n base count tail pp r3 r4 r5 r84 r85 r87 r93 r96 r65 r66 sign wide tailWide validIns validDel
    edited header plan words cells after
  let A:=base+7*count
  have nonRead (j : ℕ) : L[loc .runLive]?≠some (.core (.read j)) := by
    have op:=atLabel .runLive 0 (by change 0<5;decide)
    change L[loc .runLive+0]?=some (.core (.sub Reg.tmp Reg.live Reg.one)) at op
    change L[loc .runLive]?=some (.core (.sub Reg.tmp Reg.live Reg.one)) at op
    rw [op];intro h;cases h
  have addr (j : ℕ) (hj:j≤7) : (BitVec.ofNat w (A+j)).toNat=A+j :=word (by dsimp [A];omega)
  have tAddr:(BitVec.ofNat w tail).toNat=tail:=word (by omega)
  have neg : ((0:BitVec w)-1).msb=true := by
    change (BitVec.ofNat w 0-BitVec.ofNat w 1).msb=true;rw [smallDiff _ _ (by omega) sign];decide
  change c.cpu.mem 4=1 at r4
  change c.cpu.mem 5=0 at r5
  change c.cpu.mem 84=BitVec.ofNat w 2 at r84
  change c.cpu.mem 85=BitVec.ofNat w 3 at r85
  change c.cpu.mem 87=BitVec.ofNat w 7 at r87
  change c.cpu.mem 93=BitVec.ofNat w base at r93
  change c.cpu.mem 96=BitVec.ofNat w count at r96
  change c.cpu.mem 65=BitVec.ofNat w tail at r65
  change c.cpu.mem 66=1 at r66
  obtain ⟨hp,input,r16,r17⟩:=pp
  change c.cpu.mem 3=BitVec.ofNat w n at r3
  change c.cpu.mem 16=BitVec.ofNat w (2+q.code) at r16
  change c.cpu.mem 17=BitVec.ofNat w (pat.length) at r17
  have v1_17:c.cpu.mem 17=BitVec.ofNat w (pat.length):=r17
  have v1_5:c.cpu.mem 5=0:=r5
  let x1:=put c (loc .query+1) 20 (BitVec.ofNat w (pat.length))
  have p1:L[loc .query+0]?=some (.core (.add 20 17 5)):=atLabel .query 0 (by change 0<3;decide)
  have h1:bankRun L ω c 1=x1:=next (show bankRun L ω c 0=c by rfl) (addAt (ep:=loc .query+0) hp p1 _ (by rw [v1_17,v1_5] <;> simp [oneWord]))
  have z1:x1.cpu.mem 20=BitVec.ofNat w (pat.length):=rfl
  have v2_84:x1.cpu.mem 84=BitVec.ofNat w (2):=r84
  have v2_5:x1.cpu.mem 5=0:=r5
  let x2:=put x1 (loc .query+2) 21 (BitVec.ofNat w (2))
  have p2:L[loc .query+1]?=some (.core (.add 21 84 5)):=atLabel .query 1 (by change 1<3;decide)
  have h2:bankRun L ω c 2=x2:=next h1 (addAt (ep:=loc .query+1) rfl p2 _ (by rw [v2_84,v2_5] <;> simp [oneWord]))
  have z2:x2.cpu.mem 21=BitVec.ofNat w (2):=rfl
  let x3:=go x2 (loc .runLive)
  have p3:L[loc .query+2]?=some (.core (.jmp (loc .runLive))):=atLabel .query 2 (by change 2<3;decide)
  have h3:bankRun L ω c 3=x3:=next h2 (jumpAt (ep:=loc .query+2) rfl p3)
  have end16:x3.cpu.mem 16=BitVec.ofNat w (2+q.code):=r16
  have end17:x3.cpu.mem 17=BitVec.ofNat w (pat.length):=r17
  have end20:x3.cpu.mem 20=BitVec.ofNat w (pat.length):=z1
  have end21:x3.cpu.mem 21=BitVec.ofNat w (2):=z2
  have end65:x3.cpu.mem 65=BitVec.ofNat w (tail):=r65
  have end96:x3.cpu.mem 96=BitVec.ofNat w (count):=r96
  refine ⟨3,by decide,?_⟩
  dsimp only
  rw [h3]
  refine ⟨rfl,?_,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · intro s
    refine ⟨by simp [header,Op.words],?_,?_,?_,?_⟩
    · simpa [header,Op.words] using end21
    · change x3.cpu.mem 20 = BitVec.ofNat w c.cpu.input.length;simpa [input] using end20
    · intro j hj;simp [header,Op.words] at hj;interval_cases j
      · simpa [header,Op.words] using end16
      · simpa [header,Op.words] using end17
    · change _=header++c.cpu.input;simp [header,Op.words,feed,input]
  · simpa [edited] using end96
  · simpa [edited] using end65
  · intro i hi
    change i ∉ ({24,25,20,21,96,65,68,69,70}:Finset ℕ) at hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    obtain ⟨n24,n25,n20,n21,n96,n65,n68,n69,n70⟩:=hi
    simp [x3,x2,x1,n24,n25,n20,n21,n96,n65,n68,n69,n70]
  · apply noEarly L ω c
    intro block
    obtain ⟨⟨j,err⟩,_⟩:=block
    rw [h3] at err;exact nonRead j err
  · intro i hi;interval_cases i
    · change c.cells.support.card ≤ c.cells.support.card+10;omega
    · rw [h1];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h2];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)
    · rw [h3];exact (show c.cells.support.card ≤ c.cells.support.card+0 by omega).trans (Nat.add_le_add_left (by decide : 0 ≤ 10) _)

theorem solution (linked : LinkedProgramSpec) (R : Program) (cap initSteps : ℕ) :
    let L:=program R cap initSteps;let loc:=address R cap initSteps;
    ∀ (w : ℕ) (ω : ℕ→BitVec w) (c : BankConfig w) (o : Op) (n base count tail : ℕ),
      IngressParsed c o (loc .edit) (loc .query) → c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength n o) →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
      c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w count →
      c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
      1 < 2^(w-1) → base+7*count+7 < 2^w → tail+1 < 2^w →
      (∀ i x,o=.ins i x → i≤n) → (∀ i,o=.del i → i<n) →
      let edited:=match o with | .qry _ _=>false | _=>true;
      let header:=match o with | .qry k pat=>[2+k.code,pat.length] | _=>o.words;
      let plan:=TextScan.ofOp n o;let words:=if edited then plan.length::TextScan.words plan else [];
      let cells:=words.zipIdx.foldl (fun (f : (ℕ×ℕ)→₀BitVec w) item=>
        f.update (snapshotBank,base+7*count+item.2) (BitVec.ofNat w item.1)) c.cells;
      let after:=match o with
        | .ins i x=>queueWrite cells queueBank tail ⟨0,BitVec.ofNat w i,BitVec.ofNat w x⟩
        | .del i=>queueWrite cells queueBank tail ⟨1,BitVec.ofNat w i,0⟩
        | .qry _ _=>cells;
      ∃ steps, steps ≤ 40 ∧ let d:=bankRun L ω c steps;
        d.cpu.pc=loc .runLive ∧ d.cells=after ∧ d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧
        d.cpu.coinPos=c.cpu.coinPos ∧ (∀ s : Config w,JobInput d (feed s o.words) header) ∧
        d.cpu.mem Reg.openCount=BitVec.ofNat w (count+edited.toNat) ∧ d.cpu.mem Reg.tail=BitVec.ofNat w (tail+edited.toNat) ∧
        (∀ i, i∉({Reg.tmp,Reg.ptr,Reg.rawLeft,Reg.headerLeft,Reg.openCount,Reg.tail,
           Reg.queueBase+4,Reg.queueBase+5,Reg.queueBase+6}:Finset ℕ) → d.cpu.mem i=c.cpu.mem i) ∧
        (∀ j ≤ steps, ¬ BankCompleted L (bankRun L ω c j)) ∧ ∀ j ≤ steps,
          (bankRun L ω c j).cells.support.card ≤ c.cells.support.card+10 := by
  intro L loc w ω c o n base count tail
  cases o with
  | ins pos letter=>exact stage_ins R cap initSteps L loc (linked R cap initSteps).2 w ω c pos letter n base count tail
  | del pos=>exact stage_del R cap initSteps L loc (linked R cap initSteps).2 w ω c pos n base count tail
  | qry q pat=>exact stage_qry R cap initSteps L loc (linked R cap initSteps).2 w ω c q pat n base count tail
