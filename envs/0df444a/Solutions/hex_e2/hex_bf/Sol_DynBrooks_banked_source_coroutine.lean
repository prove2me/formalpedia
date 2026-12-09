-- Prove2me | solution 1 for DynBrooks.banked_source_coroutine
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:31:10.503794+00:00
-- url     : https://prove2.me/submissions/dcc5659e-290d-4502-a716-71de328501b5

import Definitions.hex_4d.hex_b2.Def_DynBrooks_BankedSourceCoroutine

open DynBrooks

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

private theorem blockDirect (o : VirtualStep) (b pc : ℕ) (resume : ℕ → ℕ) (blocked stuck : ℕ)
    (ready expose : Bool) : (o.block b pc resume blocked stuck ready expose).direct := by
  intro i j
  cases o with
  | data inst =>
    cases inst with
    | one _ | store _ _ | load _ _ => simp [VirtualStep.block,BankDataOp.block]
    | binary op _ _ _ => cases op <;> simp [VirtualStep.block,BankDataOp.block,BankALU.code]
  | input _ => cases ready <;> simp [VirtualStep.block]
  | output _ => cases expose <;> simp [VirtualStep.block]
  | branch _ _ | jump _ | coin _ | halt | outside => simp [VirtualStep.block]

private theorem blockShort (o : VirtualStep) (b pc : ℕ) (jump : ℕ → ℕ) (blocked stuck : ℕ) (ready expose : Bool) :
    (o.block b pc jump blocked stuck ready expose).length ≤ 5 := by
  cases o with
  | data x => cases x <;> simp [VirtualStep.block,BankDataOp.block]
  | input _ => cases ready <;> simp [VirtualStep.block]
  | output _ => cases expose <;> simp [VirtualStep.block]
  | branch _ _ | jump _ | coin _ | halt | outside => simp [VirtualStep.block]

private theorem getSafe {l : BankProgram} (hd : l.direct) (i a b : ℕ) :
    l[i]?.getD (.core .halt) ≠ .core (.load a b) ∧ l[i]?.getD (.core .halt) ≠ .core (.store a b) := by
  cases h : l[i]? with
  | none => simp
  | some x =>
    obtain ⟨hl,hs⟩ := hd a b
    obtain hx := List.mem_of_getElem? h
    simp only [Option.getD_some]
    exact ⟨fun he => hl (he ▸ hx), fun he => hs (he ▸ hx)⟩

private theorem corDirect (α : CoroutineLayout) (R : Program) : (α.code R).direct := by
  intro a b
  have hs (i : ℕ) : ∀ p,
      α.slot R p i ≠ .core (.load a b) ∧ α.slot R p i ≠ .core (.store a b) := by
    intro p
    unfold CoroutineLayout.slot
    dsimp only
    split
    · simp
    · split
      · exact getSafe (blockDirect _ _ _ _ _ _ _ _) _ a b
      · split <;> try simp
        split <;> try simp
        split <;> try simp
        split <;> try simp
        split <;> simp
  constructor <;> intro hx <;> obtain ⟨j,hj⟩ := List.mem_ofFn.mp hx
  all_goals
    split at hj
    · simp at hj
    · split at hj
      · simp at hj
      · first | exact (hs _ _).1 hj | exact (hs _ _).2 hj

private theorem dispatchLink {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?)
    (j : ℕ) (hj : j < R.length) : L[α.entry+j]?=some (.core (.bltz (α.base+j) (α.body R.length j))) := by
  rw [link j (by simp [CoroutineLayout.code]; omega)]
  simp [CoroutineLayout.code,hj,show j < R.length+1+16*R.length by omega]

private theorem outsideLink {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?) :
    L[α.entry+R.length]?=some (.core (.jmp α.stuck)) := by
  rw [link R.length (by simp [CoroutineLayout.code]; omega)]
  simp [CoroutineLayout.code,show R.length < R.length+1+16*R.length by omega]

private theorem slotLink {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?)
    (p j : ℕ) (hp : p < R.length) (hj : j < 16) : L[α.body R.length p+j]?=some (α.slot R p j) := by
  let r:=R.length+1+16*p+j
  have hr : r < R.length+1+16*R.length := by dsimp [r]; omega
  have hh : α.body R.length p+j=α.entry+r := by dsimp [r,CoroutineLayout.body]; omega
  rw [hh,link r (by simpa [CoroutineLayout.code] using hr)]
  have big : R.length < r := by dsimp [r]; omega
  have hd : (r-R.length-1)/16 = p := by dsimp [r]; omega
  have hm : (r-R.length-1)%16 = j := by dsimp [r]; omega
  simp [CoroutineLayout.code,hr,show ¬r < R.length by omega,show r ≠ R.length by omega,hd,hm]

private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl

private theorem scan {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?)
    {w : ℕ} (ω : ℕ → BitVec w) (c : BankConfig w) (p : ℕ)
    (hp : c.cpu.pc=α.entry) (marks : SourcePCMarks c α.base R.length p) (j : ℕ)
    (hj : j ≤ p) (hsize : j ≤ R.length) : bankRun L ω c j=go c (α.entry+j) := by
  induction j with
  | zero => simp [bankRun,go,←hp]
  | succ j ih =>
    have hr :=  ih (by omega) (by omega)
    have zero := marks j (by omega)
    simp only [if_neg (by omega : j ≠ p)] at zero
    have g := branchAt (c:=go c (α.entry+j)) (ω:=ω) (ep:=α.entry+j) rfl (dispatchLink link j (by omega)) false (by simp [zero])
    exact next hr g

private def Quiet {w : ℕ} (c d : BankConfig w) : Prop :=
  d.cells=c.cells ∧ d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos

private def Saved {w : ℕ} (α : CoroutineLayout) (n p : ℕ) (L : BankProgram) (ω : ℕ → BitVec w)
    (c : BankConfig w) (target t : ℕ) : Prop :=
  let d:=bankRun L ω c t
  d.cpu.pc=target ∧ SourcePCMarks d α.base n p ∧ Quiet c d ∧
  (∀ i, (i < α.base ∨ α.base+n ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
  ∀ a ≤ t, (bankRun L ω c a).cells=c.cells

private theorem saveMark {α : CoroutineLayout} {L : BankProgram} {w n p ep label : ℕ}
    (ω : ℕ → BitVec w) (c : BankConfig w) (hn : p < n) (hp : c.cpu.pc=ep)
    (hset : L[ep]?=some (.core (.sub (α.base+p) 5 4))) (hj : L[ep+1]?=some (.core (.jmp label)))
    (h4 : c.cpu.mem 4=1) (h5 : c.cpu.mem 5=0) (zeros : ∀ i < n,c.cpu.mem (α.base+i)=0) :
    Saved α n p L ω c label 2 := by
  let c1:=put c (ep+1) (α.base+p) (0-1)
  have r0 : bankRun L ω c 0=c := rfl
  have r1 : bankRun L ω c 1=c1 := next r0 (subAt hp hset _ (by rw [h4,h5]))
  have r2 : bankRun L ω c 2=go c1 label := next r1 (jumpAt rfl hj)
  unfold Saved
  rw [r2]
  refine ⟨rfl,?_,⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro j hj
    simp only [readGo,c1,readPut,Nat.add_right_inj]
    rw [zeros j hj]
  · intro j h
    simp [c1,show j ≠ α.base+p by omega]
  · intro j h
    interval_cases j
    · rfl
    · rw [r1]; rfl
    · rw [r2]; rfl

private inductive ResultClass where | next | consumed | waiting | stuck deriving DecidableEq

private def classify (ready : Bool) : VirtualStep → ResultClass
  | .input _ => if ready then .consumed else .waiting
  | .halt | .outside => .stuck
  | _ => .next

private theorem returnSite (α : CoroutineLayout) (size p v : ℕ) (o : VirtualStep) :
    o.exit α.ready (α.resume size o) (α.body size p+10) (α.body size p+12) v =
      match classify α.ready o with
      | .next => α.save size v
      | .consumed => α.saveRead size v
      | .waiting => α.body size p+10
      | .stuck => α.body size p+12 := by
  cases o <;> try rfl
  rename_i i
  cases α.ready <;> rfl

private theorem exitClass (α : CoroutineLayout) (o : VirtualStep) :
    α.exit o = match classify α.ready o with
      | .next => α.advanced | .consumed => α.consumed | .waiting => α.blocked | .stuck => α.stuck := by
  cases o <;> try rfl
  rename_i i
  unfold CoroutineLayout.exit
  cases α.ready <;> rfl

private theorem retainedPC {w : ℕ} (R : Program) (η : ℕ → BitVec w) (s : Config w)
    (o : VirtualStep) (hraw : R[s.pc]?=o.original) (ready : Bool) (hr : ready = !s.input.isEmpty)
    (hn : classify ready o ≠ .next) (hrd : classify ready o ≠ .consumed) : (step R η s).pc=s.pc := by
  cases o with
  | input i =>
    cases hi : s.input with
    | nil => simp [step,hraw,VirtualStep.original,hi]
    | cons x xs => simp [classify,hr,hi] at hrd
  | halt | outside => simp [step,hraw,VirtualStep.original]
  | _ => simp [classify] at hn

private theorem finishMark {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?)
    {w p v : ℕ} (ω : ℕ → BitVec w) (c : BankConfig w) (o : VirtualStep) (hp : p < R.length)
    (pos : c.cpu.pc=o.exit α.ready (α.resume R.length o) (α.body R.length p+10) (α.body R.length p+12) v)
    (held : classify α.ready o ≠ .next → classify α.ready o ≠ .consumed → v=p) (h4 : c.cpu.mem 4=1) (h5 : c.cpu.mem 5=0)
    (zeros : ∀ i < R.length, c.cpu.mem (α.base+i)=0) :
    ∃ t ≤ 2, Saved α R.length v L ω c (α.exit o) t := by
  rw [returnSite] at pos
  rw [exitClass]
  cases hc : classify α.ready o with
  | next =>
    rw [hc] at pos
    change c.cpu.pc=α.save R.length v at pos
    by_cases inside : v < R.length
    · rw [CoroutineLayout.save,if_pos inside] at pos
      refine ⟨2,le_rfl, saveMark ω c inside pos ?_ ?_ h4 h5 zeros⟩
      · simpa [CoroutineLayout.slot] using slotLink link v 8 inside (by decide)
      · simpa [CoroutineLayout.slot] using slotLink link v 9 inside (by decide)
    · refine ⟨0,by decide,?_⟩
      rw [CoroutineLayout.save,if_neg inside] at pos
      change c.cpu.pc=α.advanced ∧ _
      refine ⟨pos,?_,⟨rfl,rfl,rfl,rfl⟩,fun _ _ => rfl,?_⟩
      · intro i hi; simpa [bankRun,show i ≠ v by omega] using zeros i hi
      · intro a ha
        have hz : a=0 := by omega
        rw [hz]
        rfl
  | consumed =>
    rw [hc] at pos
    change c.cpu.pc=α.saveRead R.length v at pos
    by_cases inside : v < R.length
    · rw [CoroutineLayout.saveRead,if_pos inside] at pos
      refine ⟨2,le_rfl, saveMark ω c inside pos ?_ ?_ h4 h5 zeros⟩
      · simpa [CoroutineLayout.slot] using slotLink link v 14 inside (by decide)
      · simpa [CoroutineLayout.slot] using slotLink link v 15 inside (by decide)
    · refine ⟨0,by decide,?_⟩
      rw [CoroutineLayout.saveRead,if_neg inside] at pos
      change c.cpu.pc=α.consumed ∧ _
      refine ⟨pos,?_,⟨rfl,rfl,rfl,rfl⟩,fun _ _ => rfl,?_⟩
      · intro i hi; simpa [bankRun,show i ≠ v by omega] using zeros i hi
      · intro a ha
        have hz : a=0 := by omega
        rw [hz]
        rfl
  | waiting =>
    have he := held (by simp [hc]) (by simp [hc]); subst v
    simp only [hc] at pos
    refine ⟨2,le_rfl,saveMark ω c hp pos ?_ ?_ h4 h5 zeros⟩
    · simpa [CoroutineLayout.slot] using slotLink link p 10 hp (by decide)
    · simpa [CoroutineLayout.slot] using slotLink link p 11 hp (by decide)
  | stuck =>
    have he := held (by simp [hc]) (by simp [hc]); subst v
    simp only [hc] at pos
    refine ⟨2,le_rfl,saveMark ω c hp pos ?_ ?_ h4 h5 zeros⟩
    · simpa [CoroutineLayout.slot] using slotLink link p 12 hp (by decide)
    · simpa [CoroutineLayout.slot] using slotLink link p 13 hp (by decide)

private theorem virtualLink {α : CoroutineLayout} {R : Program} {L : BankProgram}
    (link : ∀ i < (α.code R).length, L[α.entry+i]?=(α.code R)[i]?)
    (p : ℕ) (hp : p < R.length) :
    let x := (VirtualStep.decode R[p]?).block α.bank p (α.resume R.length (VirtualStep.decode R[p]?)) (α.body R.length p+10) (α.body R.length p+12) α.ready α.expose
    ∀ i < x.length, L[α.body R.length p+1+i]?=x[i]? := by
  dsimp only
  intro i hi
  have short := blockShort (VirtualStep.decode R[p]?) α.bank p (α.resume R.length (VirtualStep.decode R[p]?)) (α.body R.length p+10) (α.body R.length p+12) α.ready α.expose
  have h := slotLink link p (i+1) hp (by omega)
  rw [show α.body R.length p+1+i=α.body R.length p+(i+1) by omega,h]
  simp only [CoroutineLayout.slot,Nat.add_one_ne_zero,if_false,if_pos (by omega : i+1 < 8),Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem hi]
  rfl

private theorem coreOutside {w : ℕ} (a : CoroutineLayout) (R : Program)
    (L : BankProgram) (link : ∀ i < (a.code R).length,L[a.entry+i]?=(a.code R)[i]?)
    (ω η : ℕ → BitVec w) (c : BankConfig w) (s : Config w) (hp : c.cpu.pc=a.entry)
    (hm : SourcePCMarks c a.base R.length s.pc) (hcells : ∀ i,c.cells (a.bank,i)=s.mem i)
    (hout : R.length ≤ s.pc) :
    let v:=step R η s
    ∃ t, 1 ≤ t ∧ t ≤ R.length+9 ∧ let d:=bankRun L ω c t;
      d.cpu.pc=a.exit (VirtualStep.decode R[s.pc]?) ∧ SourcePCMarks d a.base R.length v.pc ∧
      (∀ i,d.cells (a.bank,i)=v.mem i) ∧ (∀ b ≠ a.bank,∀ i,d.cells (b,i)=c.cells (b,i)) ∧
      (∀ i, 2 ≤ i → (i < a.base ∨ a.base+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
      d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output++(if a.expose then v.output.drop s.output.length else []) ∧
      d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧
      ∀ i ≤ t, (bankRun L ω c i).cells.support.card ≤ c.cells.support.card+1 := by
  intro v
  have readNone : R[s.pc]?=none := List.getElem?_eq_none hout
  have vs : v=s := by simp [v,step,readNone]
  have hscan (i : ℕ) (hi : i ≤ R.length) := scan link ω c s.pc hp hm i (by omega) hi
  have last := next (hscan R.length le_rfl) (jumpAt (ω:=ω) (ep:=a.entry+R.length) rfl (outsideLink link))
  refine ⟨R.length+1,by omega,by omega,?_⟩
  dsimp only
  rw [last,readNone,vs]
  refine ⟨rfl,hm,hcells,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl,?_,by simp [go],?_⟩
  · cases a.expose <;> simp [go]
  · intro j hj
    by_cases h : j ≤ R.length
    · rw [hscan j h]; exact Nat.le_succ _
    · rw [show j=R.length+1 by omega,last]; exact Nat.le_succ _

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
theorem solution (hstep : BankSourceStepSpec) : SourceCoroutineSpec := by
  intro α R
  refine ⟨corDirect α R,?_⟩
  intro L link w ω η c s hw hbase hp h4 h5 marks hready cells hr hc
  by_cases inside : s.pc < R.length
  · let o:=VirtualStep.decode R[s.pc]?
    let v:=step R η s
    let ep:=α.body R.length s.pc
    let taken:=go c ep
    let cleared:=put taken (ep+1) (α.base+s.pc) 0
    have hscan (i : ℕ) (hi : i ≤ s.pc) := scan link ω c s.pc hp marks i hi (by omega)
    have rsel : bankRun L ω c (s.pc+1)=taken := by
      have mark := marks s.pc inside
      simp only [if_pos rfl] at mark
      apply next (hscan s.pc le_rfl)
      exact branchAt (ep:=α.entry+s.pc) rfl (dispatchLink link s.pc inside) true (by simp [mark,BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes hw])
    have rclear : bankRun L ω c (s.pc+2)=cleared := next rsel (addAt (ep:=ep) rfl
      (by simpa [CoroutineLayout.slot,ep] using slotLink link s.pc 0 inside (by decide)) _ (by simp [taken,h5]))
    have creg (i : ℕ) (hi : i ≠ α.base+s.pc) : cleared.cpu.mem i=c.cpu.mem i := by simp [cleared,taken,hi]
    have emptyMark (i : ℕ) (hi : i < R.length) : cleared.cpu.mem (α.base+i)=0 := by
      by_cases he : i=s.pc
      · simp [he,cleared,taken]
      · rw [creg _ (by omega),marks i hi,if_neg he]
    have raw : R[s.pc]?=o.original := (hstep.1 _).symm
    have inarg (i x : ℕ) (xs : List ℕ) (h : o=.input i) (hx : s.input=x::xs) : cleared.cpu.mem 1=BitVec.ofNat w x := by
      rw [creg 1 (by omega)]
      exact hr i x xs (by simpa [h,VirtualStep.original] using raw) hx
    have coarg (i : ℕ) (h : o=.coin i) : ω cleared.cpu.coinPos=η s.coinPos :=
      hc i (by simpa [h,VirtualStep.original] using raw)
    obtain ⟨t,positive,short,hpos,hmem,hbank,hreg,hin,houtput,hcoin,_,hpeak⟩ :=
      hstep.2 o α.bank s.pc (ep+1) (α.resume R.length o) (ep+10) (ep+12) α.ready α.expose L
        (virtualLink link s.pc inside) w ω η cleared R s rfl rfl raw hready cells inarg coarg
    let mid:=bankRun L ω cleared t
    change mid.cpu.pc = o.exit α.ready (α.resume R.length o) (ep+10) (ep+12) v.pc at hpos
    have remain (i : ℕ) (hi : i < R.length) : mid.cpu.mem (α.base+i)=0 :=
      (hreg _ (by omega)).trans (emptyMark i hi)
    have m4 : mid.cpu.mem 4=1 := (hreg 4 (by decide)).trans ((creg 4 (by omega)).trans h4)
    have m5 : mid.cpu.mem 5=0 := (hreg 5 (by decide)).trans ((creg 5 (by omega)).trans h5)
    obtain ⟨a,amax,tail⟩ := finishMark link ω mid o inside hpos (retainedPC R η s o raw α.ready hready) m4 m5 remain
    obtain ⟨endpc,endmark,⟨endcells,endinput,endout,endcoins⟩,endreg,endpeak⟩ := tail
    have rmid : bankRun L ω c (s.pc+2+t)=mid := by rw [runAdd,rclear]
    have rdone : bankRun L ω c (s.pc+2+t+a)=bankRun L ω mid a := by rw [runAdd,rmid]
    refine ⟨s.pc+2+t+a,by omega,by omega,?_⟩
    dsimp only
    rw [rdone]
    refine ⟨endpc,endmark,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i; rw [endcells]; exact hmem i
    · intro b hb i; rw [endcells]; exact hbank b hb i
    · intro i hi hloc
      rw [endreg i hloc,hreg i hi,creg i (by omega)]
    · exact endinput.trans hin
    · exact endout.trans houtput
    · exact endcoins.trans hcoin
    · intro j hj
      by_cases early : j ≤ s.pc
      · rw [hscan j early]; exact Nat.le_succ _
      by_cases atBranch : j=s.pc+1
      · rw [atBranch,rsel]; exact Nat.le_succ _
      by_cases inSource : j ≤ s.pc+2+t
      · have rest : j=s.pc+2+(j-(s.pc+2)) := by omega
        rw [rest,runAdd,rclear]; exact hpeak _ (by omega)
      · have rest : j=s.pc+2+t+(j-(s.pc+2+t)) := by omega
        rw [rest,runAdd,rmid,endpeak _ (by omega)]
        exact hpeak t le_rfl
  · exact coreOutside α R L link ω η c s hp marks cells (by omega)
