-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_initialization_tape_prefix
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:19.690187+00:00
-- url     : https://prove2.me/submissions/f3e7d741-c668-4287-9d3a-e046fd6476bd

import Definitions.hex_5f.hex_8e.Def_DynApproxIdx_Main_NativeInitDispatch

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

set_option maxHeartbeats 4000000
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
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a< b) := by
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
    by_cases h : a< b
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
  | zero=> rfl
  | succ n ih=> rw [runAdd,ih];exact h
private theorem noEarly {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w) (n : ℕ)
    (done:¬BankCompleted L (bankRun L ω c n)) : ∀j≤ n,¬BankCompleted L (bankRun L ω c j) := by
  intro j hj block
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le hj
  apply done;rw [hv,runAdd,bankFixed L ω _ (blockedStep _ _ _ block)];exact block

private def Linked (L : BankProgram) (entry : ℕ) (frag : BankProgram) := ∀ j< frag.length,L[entry+j]?=frag[j]?
private theorem prefixLink {L x y : BankProgram} {e : ℕ} (h:Linked L e (x++y)) : Linked L e x := by
  intro i hi;exact (h i (by simp;omega)).trans (List.getElem?_append_left hi)
private theorem suffixLink {L x y : BankProgram} {e : ℕ} (h:Linked L e (x++y)) : Linked L (e+x.length) y := by
  intro i hi
  have t:=h (x.length+i) (by simp;omega)
  rw [List.getElem?_append_right (by omega)] at t
  simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using t

open LaunchImage (Image)
private abbrev vi {w} (c : BankConfig w) := LaunchImage.view c
private structure Travel {w} (L : BankProgram) (ω : ℕ → BitVec w) (s d : BankConfig w) (t extra : ℕ) : Prop where
  reached : bankRun L ω s t=d
  input : d.cpu.input=s.cpu.input
  output : d.cpu.output=s.cpu.output
  coins : d.cpu.coinPos=s.cpu.coinPos
  space : ∀j≤ t,(bankRun L ω s j).cells.support.card≤ s.cells.support.card+extra
private theorem Travel.then {w L} {ω : ℕ → BitVec w} {s d v : BankConfig w} {t u x y} (a : Travel L ω s d t x)
    (b : Travel L ω d v u y) : Travel L ω s v (t+u) (x+y) := by
  refine ⟨by rw [runAdd,a.reached,b.reached],b.input.trans a.input,b.output.trans a.output,b.coins.trans a.coins,?_⟩
  intro j hj;by_cases early : j≤ t
  · have := a.space j early;omega
  · have eq : j=t+(j-t) := by omega
    rw [eq,runAdd,a.reached]
    have hb := b.space (j-t) (by omega)
    have ha := a.space t le_rfl;rw [a.reached] at ha;omega
private theorem Travel.cast {w L} {ω : ℕ → BitVec w} {s d : BankConfig w} {t x t' x'} (a : Travel L ω s d t x)
    (et:t=t') (ex:x≤ x') : Travel L ω s d t' x' := by
  subst t';exact ⟨a.reached,a.input,a.output,a.coins,fun j h => le_trans (a.space j h) (by omega)⟩
private theorem jumpTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (e leave : ℕ)
    (pc : s.cpu.pc=e) (ins : L[e]?=some (jump leave)) : Travel L ω s (go s leave) 1 0 := by
  have one : bankRun L ω s 1=go s leave := jumpAt pc ins
  exact ⟨one,rfl,rfl,rfl,fun j hj => by interval_cases j <;> first | exact Nat.le_refl _ | rw [one];exact Nat.le_refl _⟩
private def legal : BankInstr → Bool
  | .core (.one _) | .core (.add ..) | .core (.sub ..) | .core (.mul ..) | .core (.udiv ..) | .put _ (.lit _) _ | .count .. => true
  | _ => false
private def puts : BankProgram → ℕ
  | [] => 0
  | .put .. :: xs => 1+puts xs
  | _ :: xs => puts xs
private theorem exec_one {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (op : BankInstr)
    (link : L[s.cpu.pc]?=some op) (valid : legal op=true) :
    let d:=bankStep L ω s
    d.cpu.pc=s.cpu.pc+1 ∧ vi d=LaunchImage.execLine (vi s) op ∧
    Travel L ω s d 1 (puts [op]) := by
  have card (b x a : ℕ) : (s.cells.update (b,x) (s.cpu.mem a)).support.card≤ s.cells.support.card+1 :=
    (Finset.card_le_card (Finsupp.support_update_subset ..)).trans (Finset.card_insert_le _ _)
  have ex : bankRun L ω s 1=bankStep L ω s := rfl
  cases op with
  | core ins =>
    cases ins <;> simp [legal] at valid <;>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,step,link,List.getElem?_map,BankInstr.coreOpcode,Config.assign]
      | simp [bankStep,step,link,List.getElem?_map,BankInstr.coreOpcode,vi,LaunchImage.view,LaunchImage.execLine,LaunchImage.Image.write,Config.assign]
  | put b key a =>
    cases key with
    | reg => simp [legal] at valid
    | lit x =>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,BankKey.eval,card]
      | simp [bankStep,link,vi,LaunchImage.view,LaunchImage.execLine,BankKey.eval]
  | count b r =>
    refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
    | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,Config.assign]
    | simp [bankStep,link,vi,LaunchImage.view,LaunchImage.execLine,LaunchImage.Image.write,LaunchImage.Image.bankCount,bankKeys,Config.assign]
  | _ => simp [legal] at valid
private theorem straightTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (ops : BankProgram) (e : ℕ) (s : BankConfig w)
    (pc : s.cpu.pc=e) (link : Linked L e ops) (valid : ∀ op∈ops,legal op=true) :
    ∃ d, Travel L ω s d ops.length (puts ops) ∧ d.cpu.pc=e+ops.length ∧ vi d=LaunchImage.execute (vi s) ops := by
  induction ops generalizing s e with
  | nil =>
    refine ⟨s,⟨rfl,rfl,rfl,rfl,?_⟩,by simpa using pc,rfl⟩
    intro j hj
    have hz : j=0 := by simpa using hj
    subst j
    exact Nat.le_refl _
  | cons op ops ih =>
    let d := bankStep L ω s
    have code : L[s.cpu.pc]?=some op := pc ▸ link 0 (by simp)
    obtain ⟨dp,di,dt⟩ := exec_one L ω s op code (valid _ (by simp))
    have tl : Linked L (e+1) ops := by
      intro j hj;have t:=link (j+1) (by simp;omega)
      simpa only [List.getElem?_cons_succ,show e+(j+1)=e+1+j by omega] using t
    obtain ⟨v,vt,vp,vm⟩ := ih (e+1) d (dp.trans (congrArg (·+1) pc)) tl (fun x hx=> valid x (by simp [hx]))
    refine ⟨v,(dt.then vt).cast (by simp;omega) (by cases op <;> simp [puts]),by simp;omega,?_⟩
    change vi v=LaunchImage.execute (LaunchImage.execLine (vi s) op) ops
    exact vm.trans (congrArg (fun z => LaunchImage.execute z ops) di)
private theorem blockTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (ops : BankProgram) (e leave : ℕ) (s : BankConfig w)
    (pc : s.cpu.pc=e) (link : Linked L e (ops++[jump leave])) (valid : ∀ op∈ops,legal op=true) :
    ∃ d, Travel L ω s d (ops.length+1) (puts ops) ∧ d.cpu.pc=leave ∧ vi d=LaunchImage.execute (vi s) ops := by
  obtain ⟨d,tr,dp,im⟩ := straightTrip L ω ops e s pc (prefixLink link) valid
  have ji := suffixLink link 0 (by simp)
  have jt := jumpTrip L ω d _ leave dp (by simpa using ji)
  exact ⟨go d leave,(tr.then jt).cast rfl (by omega),rfl,im⟩
private theorem chooseTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (e r : ℕ) (loc : Label→ℕ)
    (label : Fin 3→Label) (b : Fin 3) (pc : s.cpu.pc=e) (link : Linked L e (choose r loc label))
    (fit : 2<2^(w-1)) (reg : s.cpu.mem r=BitVec.ofNat w b.val) (one : s.cpu.mem Reg.one=1) :
    ∃ d t z, t≤5 ∧ Travel L ω s d t 0 ∧ d.cpu.pc=loc (label b) ∧ vi d=(vi s).write Reg.tmp z := by
  have op0:=link 0 (by simp [choose]);have op1:=link 1 (by simp [choose]);have op2:=link 2 (by simp [choose]);have op3:=link 3 (by simp [choose]);have op4:=link 4 (by simp [choose])
  simp [choose] at op0 op1 op2 op3 op4
  let v:=BitVec.ofNat w b.val-1
  let a:=put s (e+1) Reg.tmp v
  have t1 : bankRun L ω s 1=a := subAt pc op0 _ (by rw [reg,one])
  have sg : (a.cpu.mem Reg.tmp).msb=decide (b.val<1) := by simpa [a,v] using smallDiff (w:=w) b.val 1 (by omega) (by omega)
  have t2 := next t1 (branchAt (c:=a) (ω:=ω) rfl op1 _ sg)
  by_cases bz : b.val=0
  · have eq : b=0 := Fin.ext bz
    subst b;simp at t2
    refine ⟨_,2,v,by decide,⟨t2,rfl,rfl,rfl,?_⟩,rfl,rfl⟩
    intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [t2];exact Nat.le_refl _
  · have f : ¬b.val<1 := by omega
    simp only [decide_eq_false f,Bool.false_eq_true,if_false] at t2
    let c:=go a (e+2)
    have tc : bankRun L ω s 2=c := t2
    let d:=put c (e+3) Reg.tmp (v-1)
    have td : bankRun L ω s 3=d := next tc (subAt (c:=c) (ω:=ω) rfl op2 _ (by simp [c,a,one,Reg.one,Reg.tmp]))
    have hv : v=BitVec.ofNat w (b.val-1) := by
      change BitVec.ofNat w b.val-BitVec.ofNat w 1=_
      conv_lhs => lhs;rw [show b.val=b.val-1+1 by omega,←BitVec.ofNat_add_ofNat]
      simp
    have sg2 : (d.cpu.mem Reg.tmp).msb=decide (b.val<2) := by
      calc
        _ = decide (b.val-1<1) := by simpa [d,hv] using smallDiff (w:=w) (b.val-1) 1 (by omega) (by omega)
        _ = _ := by rw [decide_eq_decide];omega
    have te := next td (branchAt (c:=d) (ω:=ω) rfl op3 _ sg2)
    have im : vi d=(vi s).write Reg.tmp (v-1) := by simp [vi,d,c,a,go,put,Config.assign,LaunchImage.view,LaunchImage.Image.write,Function.update_idem]
    by_cases bo : b.val=1
    · have eq : b=1 := Fin.ext bo
      subst b;simp at te
      refine ⟨_,4,v-1,by decide,⟨te,rfl,rfl,rfl,?_⟩,rfl,im⟩
      intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [tc];exact Nat.le_refl _ | rw [td];exact Nat.le_refl _ | rw [te];exact Nat.le_refl _
    · have eq : b=2 := Fin.ext (by change b.val=2;omega)
      subst b;simp at te
      have tf := next te (jumpAt (ω:=ω) (show (go d ((e+3)+1)).cpu.pc=e+4 from rfl) op4)
      refine ⟨_,5,v-1,by decide,⟨tf,rfl,rfl,rfl,?_⟩,rfl,im⟩
      intro u hu;interval_cases u <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [tc];exact Nat.le_refl _ | rw [td];exact Nat.le_refl _ | rw [te];exact Nat.le_refl _ | rw [tf];exact Nat.le_refl _
open LaunchImage InitDispatch
private theorem subBranch {w} {L} {ω : ℕ→BitVec w} (s : BankConfig w) (e x y a b target : ℕ)
    (pc : s.cpu.pc=e) (op0 : L[e]?=some (.core (.sub Reg.tmp x y))) (op1 : L[e+1]?=some (neg Reg.tmp target))
    (rx : s.cpu.mem x=BitVec.ofNat w a) (ry : s.cpu.mem y=BitVec.ofNat w b) (af : a<2^(w-1)) (bf : b<2^(w-1)) :
    ∃ d,Travel L ω s d 2 0 ∧ d.cpu.pc=(if a<b then target else e+2) ∧
      vi d=(vi s).write Reg.tmp (BitVec.ofNat w a-BitVec.ofNat w b) := by
  let z:=BitVec.ofNat w a-BitVec.ofNat w b
  let h:=put s (e+1) Reg.tmp z
  have t1 : bankRun L ω s 1=h := subAt pc op0 _ (by rw [rx,ry])
  have t2:=next t1 (branchAt (c:=h) (ω:=ω) rfl op1 _ (by simpa [h,z] using smallDiff a b af bf))
  refine ⟨_,⟨t2,rfl,rfl,rfl,?_⟩,by by_cases ha : a<b <;> simp [ha,go,h,put],rfl⟩
  intro j hj;interval_cases j <;> first | exact Nat.le_refl _ | rw [t1];exact Nat.le_refl _ | rw [t2];exact Nat.le_refl _
private theorem write_twice {w} (a : Image w) (r : ℕ) (u v : BitVec w) : (a.write r u).write r v=a.write r v := by simp [Image.write,Function.update_idem]
private theorem testJump {w} {L} {ω : ℕ→BitVec w} (s : BankConfig w) (e x y a b yes no : ℕ)
    (pc : s.cpu.pc=e) (link : Linked L e [.core (.sub Reg.tmp x y),neg Reg.tmp yes,jump no])
    (rx : s.cpu.mem x=BitVec.ofNat w a) (ry : s.cpu.mem y=BitVec.ofNat w b) (af : a<2^(w-1)) (bf : b<2^(w-1)) :
    ∃ d t,t≤3 ∧ Travel L ω s d t 0 ∧ d.cpu.pc=(if a<b then yes else no) ∧
      vi d=(vi s).write Reg.tmp (BitVec.ofNat w a-BitVec.ofNat w b) := by
  obtain ⟨d,tr,p,i⟩:=subBranch (ω:=ω) s e x y a b yes pc (link 0 (by simp)) (link 1 (by simp)) rx ry af bf
  by_cases lt : a<b
  · exact ⟨d,2,by decide,tr,by simpa [lt] using p,i⟩
  · simp only [if_neg lt] at p ⊢
    have jt:=jumpTrip L ω d _ no p (link 2 (by simp))
    exact ⟨_,3,by decide,tr.then jt,rfl,i⟩
private theorem viRead {w} {u : BankConfig w} {a : Image w} {q : ℕ} {v : BitVec w} (eq : vi u=a.write q v) (r : ℕ) (ne : r≠q) :
    u.cpu.mem r=a.mem r := by change (vi u).mem r=_;rw [eq];simp [Image.write,ne]
private theorem enter {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (pc : u.cpu.pc=loc .initSlice) (ready : Bool)
    (flag : u.cpu.mem Reg.initReady=(if ready then 1 else 0)) (one : u.cpu.mem Reg.one=1) (fit : 2<2^(w-1)) :
    ∃ d t z,t≤10 ∧ Travel L ω u d t 0 ∧ d.cpu.pc=loc (if ready then .serve else .initTick) ∧
      vi d=(if ready then (vi u).write Reg.tmp z else loadImage ((vi u).write Reg.tmp z)) := by
  let e:=loc .initSlice;let xs:=bgToJob++[copy Reg.remaining Reg.initQuota]
  let first:BankProgram := [.core (.sub Reg.tmp Reg.initReady Reg.one),neg Reg.tmp (e+3),jump (loc .serve)]
  have lk : Linked L e (first++(xs++[jump (loc .initTick)])) := link .initSlice
  cases ready with
  | false=>
    obtain ⟨d1,b,h,t1,p1,i1⟩:=testJump (ω:=ω) u e Reg.initReady Reg.one 0 1 (e+3) (loc .serve) pc (prefixLink lk) flag one (by omega) (by omega)
    simp at p1
    obtain ⟨d2,t2,p2,i2⟩:=blockTrip L ω xs _ _ d1 p1 (suffixLink lk) (by decide)
    exact ⟨_,_,_,by change b+(6+1)≤10;omega,t1.then t2,p2,by rw [i2,i1];rfl⟩
  | true=>
    obtain ⟨d1,b,h,t1,p1,i1⟩:=testJump (ω:=ω) u e Reg.initReady Reg.one 1 1 (e+3) (loc .serve) pc (prefixLink lk) flag one (by omega) (by omega)
    exact ⟨_,_,_,by omega,t1,by simpa using p1,i1⟩
private theorem leaveDone {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (pc : u.cpu.pc=loc .initDone) (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) :
    ∃ d,Travel L ω u d 2 0 ∧ d.cpu.pc=loc .serve ∧ vi d=(vi u).write Reg.initReady 1 := by
  obtain ⟨d,t,p,i⟩:=blockTrip L ω [copy Reg.initReady Reg.one] _ _ u pc (link .initDone) (by decide)
  exact ⟨d,t,p,by rw [i];simp [execute,execLine,copy,vi,view,zero,one]⟩
private theorem tickTest {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (q service : ℕ) (pc : u.cpu.pc=loc .initTick)
    (rq : u.cpu.mem Reg.remaining=BitVec.ofNat w q) (rs : u.cpu.mem Reg.service=BitVec.ofNat w service)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (fit : max 2 (max q service)<2^(w-1)) :
    ∃ d t,t≤5 ∧ Travel L ω u d t 0 ∧ d.cpu.pc=loc (if q=0 ∧ service=0 then .initSave else .initTry) ∧
      d.cells=u.cells ∧ d.cpu.mem Reg.remaining=BitVec.ofNat w (q-1) ∧ ∀r,r≠Reg.tmp → r≠Reg.remaining → d.cpu.mem r=u.cpu.mem r := by
  let e:=loc .initTick
  let first : BankProgram := [.core (.sub Reg.tmp Reg.remaining Reg.one),neg Reg.tmp (e+4)]
  let mid : BankProgram := [copy Reg.remaining Reg.tmp,jump (loc .initTry)]
  let last : BankProgram := [.core (.sub Reg.tmp Reg.service Reg.one),neg Reg.tmp (loc .initSave),jump (loc .initTry)]
  have main : Linked L e (first++(mid++last)) := link .initTick
  have pf:=prefixLink main
  obtain ⟨d1,t1,p1,i1⟩:=subBranch (ω:=ω) u e Reg.remaining Reg.one q 1 (e+4) pc (pf 0 (by change 0<2;decide)) (pf 1 (by change 1<2;decide)) rq one (by omega) (by omega)
  cases q with
  | zero=>
    simp at p1
    obtain ⟨d2,b,h,t2,p2,i2⟩:=testJump (ω:=ω) d1 (e+4) Reg.service Reg.one service 1 (loc .initSave) (loc .initTry) p1 (suffixLink (suffixLink main)) ((viRead i1 _ (by decide)).trans rs) ((viRead i1 _ (by decide)).trans one) (by omega) (by omega)
    rw [i1,write_twice] at i2
    refine ⟨_,_,by omega,t1.then t2,?_,congrArg Image.cells i2,(viRead i2 _ (by decide)).trans rq,fun r h _=>viRead i2 r h⟩
    by_cases sn : service=0 <;> simp_all [show service<1 ↔ service=0 by omega]
  | succ q=>
    simp at p1
    obtain ⟨d2,t2,p2,i2⟩:=blockTrip L ω [copy Reg.remaining Reg.tmp] _ _ d1 p1 (prefixLink (suffixLink main)) (by decide)
    rw [i1] at i2
    have v : BitVec.ofNat w (q+1)-1=BitVec.ofNat w q := by rw [←BitVec.ofNat_add_ofNat];simp
    refine ⟨_,4,by decide,t1.then t2,by simpa using p2,congrArg Image.cells i2,?_,?_⟩
    · change (vi d2).mem Reg.remaining=_;rw [i2];simp [execute,execLine,copy,Image.write,Reg.zero,Reg.tmp,vi,view] at zero ⊢;simp_all [v]
    · intro r hr hn;change (vi d2).mem r=_;rw [i2];simp [execute,execLine,copy,Image.write,hr,hn,vi,view]
private theorem save {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w) (u : BankConfig w) (s : Config w) (xs : List ℕ)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (pc : u.cpu.pc=loc .initSave)
    (zero : u.cpu.mem Reg.zero=0) (empty : u.cpu.input=[]) (words : JobInput u s xs) :
    ∃ d,Travel L ω u d 5 0 ∧ d.cpu.pc=loc .sweep ∧ Saved d s.input ∧ d.cells=u.cells ∧ ∀r,r∉([104,105,106,107]:List ℕ) → d.cpu.mem r=u.cpu.mem r := by
  obtain ⟨d,t,p,i⟩:=blockTrip L ω jobToBg _ _ u pc (link .initSave) (by decide)
  rcases words with ⟨len,hl,_,regs,sx⟩;rw [empty,List.append_nil] at sx
  have rd (r : ℕ) : d.cpu.mem r=(execute (vi u) jobToBg).mem r := congrArg (fun a:Image w=>a.mem r) i
  refine ⟨_,t,p,?_,congrArg Image.cells i,?_⟩
  · rw [sx];unfold Saved;refine ⟨len,?_,?_⟩
    · rw [rd];simpa [jobToBg,execute,execLine,Image.write,copy,vi,view,zero] using hl
    · intro j hj;have lim:j≤2 := by omega
      have res:=regs j hj;interval_cases j <;> rw [rd] <;> simpa [jobToBg,execute,execLine,Image.write,copy,vi,view,zero,Reg.bgTag,Reg.bgPos,Reg.bgLetter,Reg.bgPending,Reg.tag,Reg.letter,Reg.headerLeft,Reg.position] using res
  · intro r hr;rw [rd];simp at hr;simp_all [execute,jobToBg,execLine,Image.write,copy,Reg.bgTag,Reg.bgPos,Reg.bgLetter,Reg.bgPending,vi,view]
private theorem loadValues {w} (c d : BankConfig w) (s : Config w) (z : BitVec w) (im : vi d=loadImage ((vi c).write Reg.tmp z))
    (zero : c.cpu.mem Reg.zero=0) (saved : Saved c s.input) (empty : d.cpu.input=[]) :
    JobInput d s s.input ∧ d.cpu.mem Reg.remaining=c.cpu.mem Reg.initQuota ∧ d.cells=c.cells ∧
      ∀r,r∉([16,17,18,20,21,24,108]:List ℕ) → d.cpu.mem r=c.cpu.mem r := by
  have rd (r : ℕ) : d.cpu.mem r=(loadImage ((vi c).write Reg.tmp z)).mem r := congrArg (fun a:Image w=>a.mem r) im
  rcases saved with ⟨len,hl,regs⟩
  refine ⟨⟨len,?_,?_,?_,by simp [empty]⟩,?_,congrArg Image.cells im,?_⟩
  · rw [rd];simp [loadImage,bgToJob,execute,execLine,Image.write,copy,clear,Reg.remaining,Reg.headerLeft,Reg.rawLeft,Reg.bgPending,Reg.zero,Reg.tag,Reg.position,Reg.letter,Reg.tmp,vi,view] at zero hl ⊢;simp_all
  · rw [rd];simp [loadImage,bgToJob,execute,execLine,Image.write,copy,clear,Reg.remaining,Reg.headerLeft,Reg.rawLeft,Reg.zero,Reg.tag,Reg.position,Reg.letter,Reg.tmp,vi,view,empty] at zero ⊢;simp_all
  · intro j hj;have lim:j≤2 := by omega
    have wj:=regs j hj;interval_cases j <;> rw [rd] <;> simp [loadImage,bgToJob,execute,execLine,Image.write,copy,clear,Reg.remaining,Reg.headerLeft,Reg.rawLeft,Reg.zero,Reg.tag,Reg.position,Reg.letter,Reg.tmp,Reg.bgTag,Reg.bgPos,Reg.bgLetter,vi,view] at zero wj ⊢ <;> simp_all
  · rw [rd];simp [loadImage,bgToJob,execute,execLine,Image.write,copy,clear,Reg.tmp,Reg.zero,Reg.remaining,Reg.headerLeft,Reg.rawLeft,Reg.tag,Reg.position,Reg.letter,Reg.initQuota,vi,view] at zero ⊢;simp_all
  · intro r hr;rw [rd];simp at hr;simp_all [loadImage,execute,bgToJob,execLine,Image.write,copy,clear,Reg.tag,Reg.position,Reg.letter,Reg.rawLeft,Reg.headerLeft,Reg.tmp,Reg.remaining,vi,view]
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

private theorem stepProgress {w : ℕ} (R : Program) (η : ℕ → BitVec w) (s : Config w) :
    s.output <+: (step R η s).output ∧ s.coinPos ≤ (step R η s).coinPos := by
  cases h : R[s.pc]? with
  | none => simp [step,h]
  | some ins =>
    cases ins <;> simp [step,h,Config.assign]
    all_goals split <;> simp

private theorem runProgress {w : ℕ} (R : Program) (η : ℕ → BitVec w) (s : Config w) (r : ℕ) :
    s.output <+: (run R η s r).output ∧ s.coinPos ≤ (run R η s r).coinPos := by
  induction r with
  | zero => exact ⟨List.prefix_refl _,le_rfl⟩
  | succ r ih =>
    rw [sourceNext]
    obtain ⟨hout,hcoin⟩:=stepProgress R η (run R η s r)
    exact ⟨ih.1.trans hout,ih.2.trans hcoin⟩

private theorem runningExit {w : ℕ} (θ : JobLayout) (R : Program) (s : Config w)
    (adv : θ.advanced=θ.entry) (cons : θ.consumed=θ.entry) (h : jobRunning R s) :
    θ.exit s.input (VirtualStep.decode R[s.pc]?)=θ.entry := by
  cases hr : R[s.pc]? with
  | none => simp [jobRunning,hr] at h
  | some i => cases i <;> simp_all [jobRunning,VirtualStep.decode,JobLayout.exit]

private theorem tickPick {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (q service : ℕ) (bg : Fin 3) (pc : u.cpu.pc=loc .initTick)
    (rq : u.cpu.mem Reg.remaining=BitVec.ofNat w q) (rs : u.cpu.mem Reg.service=BitVec.ofNat w service) (bank : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (fit : max 2 (max q service)<2^(w-1)) (active : ¬(q=0 ∧ service=0)) :
    ∃ d t,t≤10 ∧ Travel L ω u d t 0 ∧ d.cpu.pc=loc (.initImage bg) ∧
      d.cells=u.cells ∧ d.cpu.mem Reg.remaining=BitVec.ofNat w (q-1) ∧ ∀r,r≠Reg.tmp → r≠Reg.remaining → d.cpu.mem r=u.cpu.mem r := by
  obtain ⟨d1,b,h,t1,p1,c1,r1,f1⟩:=tickTest R cap slice L loc ω u link q service pc rq rs one zero fit
  rw [if_neg active] at p1
  obtain ⟨d2,b2,z2,h2,t2,p2,i2⟩:=chooseTrip L ω d1 _ Reg.background loc Label.initImage bg p1 (link .initTry) (by omega) ((f1 _ (by decide) (by decide)).trans bank) ((f1 _ (by decide) (by decide)).trans one)
  exact ⟨_,_,by omega,t1.then t2,p2,(congrArg Image.cells i2).trans c1,(viRead i2 _ (by decide)).trans r1,fun r h0 h1=>(viRead i2 r h0).trans (f1 r h0 h1)⟩
private theorem tickSave {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (pc : u.cpu.pc=loc .initTick)
    (rq : u.cpu.mem Reg.remaining=0) (rs : u.cpu.mem Reg.service=0) (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0)
    (fit : 2<2^(w-1)) (s : Config w) (xs : List ℕ) (words : JobInput u s xs) (empty : u.cpu.input=[]) :
    ∃ d t,t≤10 ∧ Travel L ω u d t 0 ∧ d.cpu.pc=loc .sweep ∧ Saved d s.input ∧ d.cells=u.cells ∧
      ∀r,r∉([24,104,105,106,107,108]:List ℕ) → d.cpu.mem r=u.cpu.mem r := by
  obtain ⟨d1,b,h,t1,p1,c1,r1,f1⟩:=tickTest R cap slice L loc ω u link 0 0 pc rq rs one zero (by simpa using fit)
  simp at p1
  obtain ⟨len,head,raw,regs,inp⟩:=words
  have hw : JobInput d1 s xs := by
    refine ⟨len,(f1 _ (by decide) (by decide)).trans head,?_,?_,?_⟩
    · rw [t1.input];exact (f1 _ (by decide) (by decide)).trans raw
    · intro j hj;exact (f1 _ (by change 16+j≠24;omega) (by change 16+j≠108;omega)).trans (regs j hj)
    · rw [t1.input];exact inp
  obtain ⟨d2,t2,p2,ss,c2,f2⟩:=save R cap slice L loc ω d1 s xs link p1 ((f1 _ (by decide) (by decide)).trans zero) (t1.input.trans empty) hw
  refine ⟨_,_,by omega,t1.then t2,p2,ss,c2.trans c1,?_⟩
  intro r nr;simp at nr;rw [f2 r (by simp;tauto),f1 r (by exact nr.1) (by exact nr.2.2.2.2.2)]
private def safeReg (R : Program) (b : Fin 3) (r : ℕ) : Prop := 2≤r ∧ (r<16 ∨ 22≤r) ∧
  r∉([24,103,104,105,106,107,108]:List ℕ) ∧ (r<sourceMarks R b ∨ sourceMarks R b+R.length≤r)
private structure Match {w} (R : Program) (b : Fin 3) (c d : BankConfig w) (s y : Config w) : Prop where
  marks : SourcePCMarks d (sourceMarks R b) R.length y.pc
  bank : ∀ a,d.cells (b.val,a)=y.mem a
  other : ∀ j≠b.val,∀ a,d.cells (j,a)=c.cells (j,a)
  file : ∀r,safeReg R b r → d.cpu.mem r=c.cpu.mem r
  input : d.cpu.input=[]
  output : d.cpu.output=c.cpu.output
  coins : d.cpu.coinPos=c.cpu.coinPos+(y.coinPos-s.coinPos)
private theorem Match.control {w R b} {c d e : BankConfig w} {s y : Config w} (m : Match R b c d s y)
    (inP : e.cpu.input=d.cpu.input) (outP : e.cpu.output=d.cpu.output) (coinP : e.cpu.coinPos=d.cpu.coinPos)
    (cells : e.cells=d.cells) (frame : ∀r,safeReg R b r → e.cpu.mem r=d.cpu.mem r) (high : ∀i<R.length,e.cpu.mem (sourceMarks R b+i)=d.cpu.mem (sourceMarks R b+i)) : Match R b c e s y :=
  ⟨fun i hi=>(high i hi).trans (m.marks i hi),fun a=>by rw [cells];exact m.bank a,fun j hj a=>by rw [cells];exact m.other j hj a,
   fun r h=>(frame r h).trans (m.file r h),inP.trans m.input,outP.trans m.output,coinP.trans m.coins⟩
private theorem safeLow {R b r} (lo:2≤r) (low:r<16 ∨ 22≤r) (skip:r∉([24,103,104,105,106,107,108]:List ℕ)) (hi:r<128) : safeReg R b r :=
  ⟨lo,low,skip,Or.inl (lt_of_lt_of_le hi (by simp [sourceMarks]))⟩
private theorem realTick {w} (core : StreamingJobStepSpec) (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω η : ℕ→BitVec w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (u d : BankConfig w) (s y : Config w) (xs : List ℕ)
    (q service : ℕ) (bg : Fin 3) (pc : d.cpu.pc=loc .initTick) (matchD : Match R bg u d s y) (words : JobInput d y xs)
    (rq : d.cpu.mem Reg.remaining=BitVec.ofNat w q) (rs : u.cpu.mem Reg.service=BitVec.ofNat w service) (bank : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (fit : max 6 (max q service)<2^(w-1)) (act : ¬(q=0 ∧ service=0))
    (coins : ∀dst,R[y.pc]?=some (.coin dst) → ω d.cpu.coinPos=η y.coinPos) (mono : s.coinPos≤y.coinPos) :
    let θ:=sourceLayout R bg (loc (.initImage bg)) (loc .initTick) (loc .initDone) (loc .trap) false
    let v:=step R η y
    ∃ e t,1≤t ∧ t≤R.length+35 ∧ bankRun L ω d t=e ∧ e.cpu.pc=θ.exit y.input (VirtualStep.decode R[y.pc]?) ∧ Match R bg u e s v ∧
      (∃ h,JobInput e v h) ∧ e.cpu.mem Reg.remaining=BitVec.ofNat w (q-1) ∧
      e.cpu.mem Reg.initReady=d.cpu.mem Reg.initReady ∧
      ∀j≤t,((bankRun L ω d j).cells.support.card:ℕ∞)≤(otherBankCells u bg.val:ℕ∞)+usedCells y+1 := by
  intro θ v
  have loweq (r : ℕ) (lo:2≤r) (bnd:r<16 ∨ 22≤r) (skip:r∉([24,103,104,105,106,107,108]:List ℕ)) (hi:r<128) := matchD.file r (safeLow lo bnd skip hi)
  obtain ⟨a,t,h,t1,p1,c1,r1,f1⟩:=tickPick R cap slice L loc ω d link q service bg pc rq ((loweq _ (by decide) (by decide) (by decide) (by decide)).trans rs) ((loweq _ (by decide) (by decide) (by decide) (by decide)).trans bank) ((loweq _ (by decide) (by decide) (by decide) (by decide)).trans one) ((loweq _ (by decide) (by decide) (by decide) (by decide)).trans zero) (by omega) act
  have high : 128≤ sourceMarks R bg := by simp [sourceMarks]
  have high' : 22≤θ.base := by change 22≤ sourceMarks R bg;omega
  have m1:=matchD.control t1.input t1.output t1.coins c1 (fun r hr=>f1 r (by have h:=hr.2.2.1;simp at h;exact h.1) (by have h:=hr.2.2.1;simp at h;exact h.2.2.2.2.2.2)) (fun i _=>f1 _ (by change _≠24;omega) (by change _≠108;omega))
  obtain ⟨len,hd,raw,reg,inp⟩:=words
  have wi : JobInput a y xs := by
    refine ⟨len,(f1 _ (by decide) (by decide)).trans hd,?_,fun j hj=>(f1 _ (by change 16+j≠24;omega) (by change 16+j≠108;omega)).trans (reg j hj),?_⟩
    · rw [t1.input];exact (f1 _ (by decide) (by decide)).trans raw
    · rw [t1.input];exact inp
  have al : ∀i<(θ.code R).length,L[θ.entry+i]?=(θ.code R)[i]? := link (.initImage bg)
  obtain ⟨vtime,lb,ub,pc2,m2,wh,raw2,b2,o2,fr2,oo,cc,pfx⟩:=(core θ R).2 L al w ω η a y xs high' (by omega) (by rw [m1.input];change 1<2^(w-1);omega) p1 ((m1.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans one) ((m1.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans zero) m1.marks wi m1.bank (fun dst h=>t1.coins ▸ coins dst h)
  let e:=bankRun L ω a vtime
  have mv:y.coinPos≤v.coinPos := (stepProgress R η y).2
  have peak:=currentSpace bg.val u d y matchD.bank matchD.other
  have eq:bankRun L ω d (t+vtime)=e := by rw [runAdd,t1.reached]
  refine ⟨e,_,by omega,by omega,eq,pc2,⟨m2,b2,fun j hj x => (o2 j hj x).trans (m1.other j hj x),fun r hr => (fr2 r hr.1 hr.2.1 hr.2.2.2).trans (m1.file r hr),?_,?_,?_⟩,wh,?_,?_,?_⟩
  · apply List.length_eq_zero_iff.mp;rw [m1.input] at raw2;exact Nat.eq_zero_of_le_zero raw2
  · simpa [θ,sourceLayout,m1.output] using oo
  · change e.cpu.coinPos=_;change e.cpu.coinPos=a.cpu.coinPos+(v.coinPos-y.coinPos) at cc;rw [cc,m1.coins];omega
  · exact (fr2 _ (by decide) (by decide) (Or.inl (by change 108<sourceMarks R bg;omega))).trans r1
  · exact (fr2 _ (by decide) (by decide) (Or.inl (by change 103<sourceMarks R bg;omega))).trans (f1 _ (by decide) (by decide))
  · intro j hj;by_cases before:j≤t
    · have hcard:=t1.space j before;have z:((bankRun L ω d j).cells.support.card:ℕ∞)≤(d.cells.support.card:ℕ∞) := by exact_mod_cast hcard
      rw [peak] at z;exact z.trans (le_add_of_nonneg_right (by simp))
    · rw [show j=t+(j-t) by omega,runAdd,t1.reached];have hx:=pfx (j-t) (by omega)
      rw [c1] at hx;rw [←peak];exact_mod_cast hx
private theorem activeExit {w} (R : Program) (loc : Label→ℕ) (b : Fin 3) (y : Config w) (run : jobRunning R y) :
    let θ:=sourceLayout R b (loc (.initImage b)) (loc .initTick) (loc .initDone) (loc .trap) false
    θ.exit y.input (VirtualStep.decode R[y.pc]?)=loc .initTick := by
  cases hr : R[y.pc]? with
  | none=>simp [jobRunning,hr] at run
  | some i=>cases i <;> simp_all [jobRunning,VirtualStep.decode,JobLayout.exit,sourceLayout]
private theorem partialInit {w} (core : StreamingJobStepSpec) (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω η : ℕ→BitVec w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (u c : BankConfig w) (s : Config w) (header : List ℕ)
    (q service : ℕ) (bg : Fin 3) (pc : c.cpu.pc=loc .initTick) (initial : Match R bg u c s s) (words : JobInput c s header)
    (rq : c.cpu.mem Reg.remaining=BitVec.ofNat w q) (rs : u.cpu.mem Reg.service=BitVec.ofNat w service) (bank : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (fit : max 6 (max q service)<2^(w-1))
    (n : ℕ) (budget : n≤q ∨ 0<service) (live : ∀i<n,jobRunning R (run R η s i))
    (coins : ∀i<n,∀dst,let y:=run R η s i;R[y.pc]?=some (.coin dst) → ω (u.cpu.coinPos+(y.coinPos-s.coinPos))=η y.coinPos) :
    let y:=run R η s n
    ∃ d t,n≤t ∧ t≤n*(R.length+35) ∧ bankRun L ω c t=d ∧ d.cpu.pc=loc .initTick ∧ Match R bg u d s y ∧
      (∃ h,JobInput d y h) ∧ d.cpu.mem Reg.remaining=BitVec.ofNat w (q-n) ∧ d.cpu.mem Reg.initReady=c.cpu.mem Reg.initReady ∧
      ∀j≤t,∃ i≤n,((bankRun L ω c j).cells.support.card:ℕ∞)≤(otherBankCells u bg.val:ℕ∞)+usedCells (run R η s i)+1 := by
  induction n with
  | zero=>
    refine ⟨c,0,le_rfl,by simp,rfl,pc,initial,⟨header,words⟩,by simpa using rq,rfl,?_⟩
    intro j hj
    have z:j=0 := by omega
    subst j;refine ⟨0,le_rfl,?_⟩
    change (c.cells.support.card:ℕ∞)≤(otherBankCells u bg.val:ℕ∞)+usedCells s+1
    rw [currentSpace bg.val u c s initial.bank initial.other];exact le_add_of_nonneg_right (by simp)
  | succ n ih=>
    obtain ⟨d,t,lt,ht,atD,pcD,md,⟨h,hw⟩,rm,flag,peak⟩:=ih (by omega) (fun i hi=>live i (by omega)) (fun i hi=>coins i (by omega))
    let y:=run R η s n
    obtain ⟨d2,b,lb,hb,to2,p2,m2,wh,r2,flag2,peak2⟩:=realTick core R cap slice L loc ω η link u d s y h (q-n) service bg pcD md hw rm rs bank one zero (by omega) (by omega) (fun dst coin=>md.coins ▸ coins n (by omega) dst coin) (runProgress R η s n).2
    rw [activeExit R loc bg y (live n (by omega))] at p2
    have body : step R η y=run R η s (n+1) := (sourceNext ..).symm
    refine ⟨d2,t+b,by omega,by rw [Nat.succ_mul];omega,by rw [runAdd,atD,to2],p2,body ▸ m2,body ▸ wh,by simpa [Nat.sub_sub] using r2,flag2.trans flag,?_⟩
    intro j hj;by_cases before:j≤t
    · obtain ⟨i,hi,pi⟩:=peak j before;exact ⟨i,by omega,pi⟩
    · rw [show j=t+(j-t) by omega,runAdd,atD];exact ⟨n,by omega,peak2 (j-t) (by omega)⟩
private theorem stopInit {w} (core : StreamingJobStepSpec) (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω η : ℕ→BitVec w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (u d : BankConfig w) (s y : Config w) (xs : List ℕ)
    (q service : ℕ) (bg : Fin 3) (pc : d.cpu.pc=loc .initTick) (matchD : Match R bg u d s y) (words : JobInput d y xs)
    (rq : d.cpu.mem Reg.remaining=BitVec.ofNat w q) (rs : u.cpu.mem Reg.service=BitVec.ofNat w service) (bank : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (fit : max 6 (max q service)<2^(w-1)) (act : ¬(q=0 ∧ service=0))
    (completed : IsCompleted R y) (mono:s.coinPos≤y.coinPos) :
    ∃ e t,t≤R.length+37 ∧ bankRun L ω d t=e ∧ e.cpu.pc=loc .serve ∧ Match R bg u e s y ∧ e.cpu.mem Reg.initReady=1 ∧
      ∀j≤t,((bankRun L ω d j).cells.support.card:ℕ∞)≤(otherBankCells u bg.val:ℕ∞)+usedCells y+1 := by
  obtain ⟨⟨r,ins⟩,inp⟩:=completed
  have st : step R η y=y := by simp [step,ins,inp]
  obtain ⟨v,t,_,ht,toV,pv,mv,_,_,_,pk⟩:=realTick core R cap slice L loc ω η link u d s y xs q service bg pc matchD words rq rs bank one zero fit act (by intro j h;rw [ins] at h;cases h) mono
  simp [sourceLayout,JobLayout.exit,VirtualStep.decode,inp,ins] at pv
  rw [st] at mv
  obtain ⟨e,te,pe,ie⟩:=leaveDone R cap slice L loc ω v link pv ((mv.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans one) ((mv.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans zero)
  have high:128≤ sourceMarks R bg := by simp [sourceMarks]
  have me:=mv.control te.input te.output te.coins (congrArg Image.cells ie) (fun r hr=>viRead ie r (by have z:=hr.2.2.1;simp at z;exact z.2.1)) (fun i _=>viRead ie _ (by change _≠103;omega))
  refine ⟨e,t+2,by omega,by rw [runAdd,toV,te.reached],pe,me,?_,?_⟩
  · change (vi e).mem Reg.initReady=_;rw [ie];simp [Image.write]
  · intro j hj;by_cases before:j≤t
    · exact pk j before
    · rw [show j=t+(j-t) by omega,runAdd,toV];have h:=te.space (j-t) (by omega)
      have hn : ((bankRun L ω v (j-t)).cells.support.card:ℕ∞)≤(v.cells.support.card:ℕ∞) := by exact_mod_cast h
      rw [currentSpace bg.val u v y mv.bank mv.other] at hn;exact hn.trans (le_add_of_nonneg_right (by simp))
private theorem saveInit {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (u d : BankConfig w) (s y : Config w) (xs : List ℕ) (bg : Fin 3)
    (pc : d.cpu.pc=loc .initTick) (m : Match R bg u d s y) (words : JobInput d y xs) (rq : d.cpu.mem Reg.remaining=0) (rs : u.cpu.mem Reg.service=0)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (fit : 2<2^(w-1)) :
    ∃ e t,t≤10 ∧ bankRun L ω d t=e ∧ e.cpu.pc=loc .sweep ∧ Match R bg u e s y ∧ Saved e y.input ∧ e.cpu.mem Reg.initReady=d.cpu.mem Reg.initReady ∧
      ∀j≤t,((bankRun L ω d j).cells.support.card:ℕ∞)≤(otherBankCells u bg.val:ℕ∞)+usedCells y+1 := by
  have high:128≤ sourceMarks R bg := by simp [sourceMarks]
  obtain ⟨e,t,ht,tr,p,saved,cells,fr⟩:=tickSave R cap slice L loc ω d link pc rq ((m.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans rs) ((m.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans one) ((m.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans zero) fit y xs words m.input
  have me:=m.control tr.input tr.output tr.coins cells (fun r hr=>fr r (by have z:=hr.2.2.1;simp at z ⊢;tauto)) (fun i _=>fr _ (by simp;omega))
  refine ⟨_,_,ht,tr.reached,p,me,saved,fr _ (by decide),?_⟩
  intro j hj;have a:=tr.space j hj;have a' : ((bankRun L ω d j).cells.support.card:ℕ∞)≤(d.cells.support.card:ℕ∞) := by exact_mod_cast a
  rw [currentSpace bg.val u d y m.bank m.other] at a';exact a'.trans (le_add_of_nonneg_right (by simp))
private theorem ending {w} (core : StreamingJobStepSpec) (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω η : ℕ→BitVec w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (u d : BankConfig w) (s y : Config w) (xs : List ℕ)
    (q service : ℕ) (bg : Fin 3) (finish : Bool) (pc : d.cpu.pc=loc .initTick) (matchD : Match R bg u d s y) (words : JobInput d y xs)
    (rq : d.cpu.mem Reg.remaining=BitVec.ofNat w q) (rs : u.cpu.mem Reg.service=BitVec.ofNat w service) (bank : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (fit : max 6 (max q service)<2^(w-1))
    (done : if finish then (¬(q=0 ∧ service=0) ∧ IsCompleted R y) else q=0 ∧ service=0)
    (flag : d.cpu.mem Reg.initReady=0) (mono:s.coinPos≤y.coinPos) :
    ∃ e t,t≤R.length+37 ∧ bankRun L ω d t=e ∧ e.cpu.pc=loc (if finish then .serve else .sweep) ∧ Match R bg u e s y ∧
      (finish=false → Saved e y.input) ∧ e.cpu.mem Reg.initReady=(if finish then 1 else 0) ∧
      ∀j≤t,((bankRun L ω d j).cells.support.card:ℕ∞)≤(otherBankCells u bg.val:ℕ∞)+usedCells y+1 := by
  cases finish with
  | true=>
    obtain ⟨e,t,h,g,p,m,f,peak⟩:=stopInit core R cap slice L loc ω η link u d s y xs q service bg pc matchD words rq rs bank one zero fit done.1 done.2 mono
    exact ⟨_,_,h,g,p,m,by simp,f,peak⟩
  | false=>
    change q=0 ∧ service=0 at done;rcases done with ⟨rfl,rfl⟩
    obtain ⟨e,t,h,g,p,m,sv,f,peak⟩:=saveInit R cap slice L loc ω link u d s y xs bg pc matchD words rq rs one zero (by omega)
    exact ⟨_,_,by omega,g,p,m,fun _=>sv,f.trans flag,peak⟩

private theorem lastNotBlocked {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (d : BankConfig w) (finish : Bool) (pc : d.cpu.pc=loc (if finish then .serve else .sweep)) : ¬BankCompleted L d := by
  rintro ⟨⟨r,h⟩,_⟩;rw [pc] at h
  cases finish with
  | false=>
    have op:=link .sweep 0 (by change 0<6;decide)
    have first : L[loc .sweep]?=some (copy (Reg.retireBase+2) Reg.sweepQuota) := op
    change L[loc .sweep]?=some (.core (.read r)) at h;rw [first] at h;cases h
  | true=>
    have op:=link .serve 0 (by change 0<7;decide)
    have first : L[loc .serve]?=some (.core (.sub Reg.tmp Reg.service Reg.one)) := op
    change L[loc .serve]?=some (.core (.read r)) at h;rw [first] at h;cases h

private theorem hostUntil {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (ops : List (List ℕ)) (last i : ℕ)
    (c : BankConfig w) (n : ℕ) (early : ∀ a<n,¬BankCompleted L (bankRun L ω c a)) :
    (hostTick L ops last ω)^[n] (⟨i,c⟩:HostCursor w)=⟨i,bankRun L ω c n⟩ := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Function.iterate_succ_apply',ih (fun a ha=>early _ (by omega))]
    have openNow:=early n (by omega)
    simp only [hostTick,openNow,if_false]
    change (⟨i,bankStep L ω (bankRun L ω c n)⟩:HostCursor w)=⟨i,_⟩
    rw [show bankRun L ω c (n+1)=bankStep L ω (bankRun L ω c n) from Function.iterate_succ_apply' _ _ _]


private theorem hostMoves {w : ℕ} (L : BankProgram) (ops : List (List ℕ)) (last : ℕ) (ω : ℕ→BitVec w)
    (init : HostCursor w) (r i : ℕ) (c : BankConfig w) (start:(hostTick L ops last ω)^[r] init=⟨i,c⟩)
    (t : ℕ) (openNow:¬BankCompleted L (bankRun L ω c t)) :
    (hostTick L ops last ω)^[t+r] init=⟨i,bankRun L ω c t⟩:=by
  rw [Function.iterate_add_apply,start];exact hostUntil L ω ops last i c t (fun j hj=>noEarly L ω c t openNow j hj.le)

private theorem nonCoin {w : ℕ} (R : Program) (η : ℕ→BitVec w) (s : Config w) (none:¬∃ z, R[s.pc]?=some (.coin z)) :
    (step R η s).coinPos=s.coinPos := by
  cases h:R[s.pc]? with
  | none=>simp [step,h]
  | some op=>cases op <;>try simp [step,h,Config.assign] <;>first | split <;>simp | exact (none ⟨_,h⟩).elim
private theorem pickNotBlocked {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (d : BankConfig w) (b : Fin 3) (pc : d.cpu.pc=loc (.initImage b)) : ¬BankCompleted L d := by
  have po:=link (.initImage b) 0 (by simp [block,JobLayout.code,JobLayout.pre])
  have first : L[loc (.initImage b)]?=some (.core (.sub 19 21 4)) := po
  rintro ⟨⟨r,h⟩,_⟩;rw [pc,first] at h;cases h
private def CoinRoute {w} (R : Program) (loc : Label→ℕ) (bg : Fin 3) (ω η : ℕ→BitVec w) (seen : ℕ→ℕ→ℕ) (id : ℕ) (reach : BankConfig w→Prop) : Prop :=
  ∀ c y h,reach c → c.cpu.pc=loc (.initImage bg) → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.input=[] →
    SourcePCMarks c (sourceMarks R bg) R.length y.pc → JobInput c y h → (∀a,c.cells (bg.val,a)=y.mem a) → seen c.cpu.coinPos id=y.coinPos →
    ∀dst,R[y.pc]?=some (.coin dst) → ω c.cpu.coinPos=η y.coinPos ∧ seen (c.cpu.coinPos+1)=Function.update (seen c.cpu.coinPos) id (y.coinPos+1)
private theorem acquire {w} (core : StreamingJobStepSpec) (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω η : ℕ→BitVec w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (u c : BankConfig w) (s : Config w) (header : List ℕ)
    (q service : ℕ) (bg : Fin 3) (pc : c.cpu.pc=loc .initTick) (initial : Match R bg u c s s) (words : JobInput c s header)
    (rq : c.cpu.mem Reg.remaining=BitVec.ofNat w q) (rs : u.cpu.mem Reg.service=BitVec.ofNat w service) (bank : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (fit : max 6 (max q service)<2^(w-1))
    (n : ℕ) (budget : n≤q ∨ 0<service) (live : ∀i<n,jobRunning R (run R η s i))
    (reach : BankConfig w→Prop) (rc : reach c) (advance : ∀d t,reach d → ¬BankCompleted L (bankRun L ω d t) → reach (bankRun L ω d t))
    (seen : ℕ→ℕ→ℕ) (id : ℕ) (sc : seen u.cpu.coinPos id=s.coinPos) (route : CoinRoute R loc bg ω η seen id reach) :
    let y:=run R η s n;let pos:=u.cpu.coinPos+(y.coinPos-s.coinPos)
    (∀ i<n,∀ dst,let x:=run R η s i;R[x.pc]?=some (.coin dst) → ω (u.cpu.coinPos+(x.coinPos-s.coinPos))=η x.coinPos) ∧
      seen pos id=y.coinPos ∧ ∀ j≠id,seen pos j=seen u.cpu.coinPos j := by
  induction n with
  | zero=>simp [run,sc]
  | succ n ih=>
    obtain ⟨wordsPrev,countPrev,othersPrev⟩:=ih (by omega) (fun i hi=>live i (by omega))
    let y:=run R η s n
    let pos:=u.cpu.coinPos+(y.coinPos-s.coinPos)
    obtain ⟨d,t,_,_,td,pd,md,⟨h,hw⟩,rm,_,_⟩:=partialInit core R cap slice L loc ω η link u c s header q service bg pc initial words rq rs bank one zero fit n (by omega) (fun i hi=>live i (by omega)) wordsPrev
    have loweq (r : ℕ) (lo:2≤r) (low:r<16 ∨ 22≤r) (skip:r∉([24,103,104,105,106,107,108]:List ℕ)) (hi:r<128) := md.file r (safeLow lo low skip hi)
    obtain ⟨e,b,_,te,pe,ce,_,fe⟩:=tickPick R cap slice L loc ω d link (q-n) service bg pd rm ((loweq _ (by decide) (by decide) (by decide) (by decide)).trans rs) ((loweq _ (by decide) (by decide) (by decide) (by decide)).trans bank) ((loweq _ (by decide) (by decide) (by decide) (by decide)).trans one) ((loweq _ (by decide) (by decide) (by decide) (by decide)).trans zero) (by omega) (by omega)
    have endRun : bankRun L ω c (t+b)=e := by rw [runAdd,td,te.reached]
    have re:reach e := endRun ▸ advance c (t+b) rc (by rw [endRun];exact pickNotBlocked R cap slice L loc link e bg pe)
    have high:128≤ sourceMarks R bg := by simp [sourceMarks]
    have me:=md.control te.input te.output te.coins ce (fun r hr=>fe r (by have z:=hr.2.2.1;simp at z;exact z.1) (by have z:=hr.2.2.1;simp at z;exact z.2.2.2.2.2.2)) (fun i _=>fe _ (by change _≠24;omega) (by change _≠108;omega))
    have whe : JobInput e y h := by
      obtain ⟨ln,head,raw,reg,inp⟩:=hw;refine ⟨ln,(fe _ (by decide) (by decide)).trans head,?_,fun j hj=>(fe _ (by change 16+j≠24;omega) (by change 16+j≠108;omega)).trans (reg j hj),?_⟩
      · rw [te.input];exact (fe _ (by decide) (by decide)).trans raw
      · rw [te.input];exact inp
    have draw := route e y h re pe ((me.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans one) ((me.file _ (safeLow (by decide) (by decide) (by decide) (by decide))).trans zero) me.input me.marks whe me.bank (me.coins ▸ countPrev)
    have atPos:e.cpu.coinPos=pos := me.coins
    rw [atPos] at draw
    change (∀i<n+1,∀ dst,let x:=run R η s i;R[x.pc]?=some (.coin dst) → ω (u.cpu.coinPos+(x.coinPos-s.coinPos))=η x.coinPos) ∧ _
    constructor
    · intro i hi dst x hc;by_cases eq:i=n
      · subst i;exact (draw dst hc).1
      · exact wordsPrev i (by omega) dst hc
    · rw [sourceNext];change seen (u.cpu.coinPos+((step R η y).coinPos-s.coinPos)) id=(step R η y).coinPos ∧ _
      by_cases existsCoin : ∃ dst,R[y.pc]?=some (.coin dst)
      · obtain ⟨dst,coin⟩:=existsCoin
        have plus : (step R η y).coinPos=y.coinPos+1 := by simp [step,coin,Config.assign]
        have mono:s.coinPos≤y.coinPos := (runProgress R η s n).2
        have index:u.cpu.coinPos+(y.coinPos+1-s.coinPos)=pos+1 := by dsimp [pos];omega
        change seen (u.cpu.coinPos+((step R η y).coinPos-s.coinPos)) id=(step R η y).coinPos ∧ ∀ j≠id,seen (u.cpu.coinPos+((step R η y).coinPos-s.coinPos)) j=seen u.cpu.coinPos j
        rw [plus,index,(draw dst coin).2];simp only [Function.update_self,true_and];intro j ne;rw [Function.update_of_ne ne];exact othersPrev j ne
      · have same:=nonCoin R η y existsCoin
        change seen (u.cpu.coinPos+((step R η y).coinPos-s.coinPos)) id=(step R η y).coinPos ∧ ∀ j≠id,seen (u.cpu.coinPos+((step R η y).coinPos-s.coinPos)) j=seen u.cpu.coinPos j
        rw [same];exact ⟨countPrev,othersPrev⟩

private theorem tickNotBlocked {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (d : BankConfig w) (p : d.cpu.pc=loc .initTick) : ¬BankCompleted L d := by
  rintro ⟨⟨r,h⟩,_⟩;have first : L[loc .initTick]?=some (.core (.sub Reg.tmp Reg.remaining Reg.one)) := link .initTick 0 (by change 0<7;decide)
  rw [p,first] at h;cases h
theorem solution (core : StreamingJobStepSpec) (linked : LinkedProgramSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    let tick:=hostTick L (σ.map Op.words) last ω;let reach:=fun c:BankConfig w=>∃ t,tick^[t] (initialCursor w k)=⟨op,c⟩
    let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    ∀ (u : BankConfig w) (s : Config w) (q service : ℕ) (bg : Fin 3),reach u → u.cpu.pc=loc .initSlice →
    u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.input=[] → u.cpu.mem Reg.initReady=0 →
    u.cpu.mem Reg.initQuota=BitVec.ofNat w q → u.cpu.mem Reg.service=BitVec.ofNat w service → u.cpu.mem Reg.background=BitVec.ofNat w bg.val →
    max 6 (max q service)<2^(w-1) → InitDispatch.Saved u s.input → SourcePCMarks u (sourceMarks R bg) R.length s.pc →
    (∀ a,u.cells (bg.val,a)=s.mem a) → seen u.cpu.coinPos id=s.coinPos →
    (∀ (c : BankConfig w) (y : Config w) (h : List ℕ),reach c → c.cpu.pc=loc (.initImage bg) → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.input=[] →
      SourcePCMarks c (sourceMarks R bg) R.length y.pc → JobInput c y h → (∀a,c.cells (bg.val,a)=y.mem a) → seen c.cpu.coinPos id=y.coinPos →
      ∀dst,R[y.pc]?=some (.coin dst) → ω c.cpu.coinPos=η y.coinPos ∧ seen (c.cpu.coinPos+1)=Function.update (seen c.cpu.coinPos) id (y.coinPos+1)) →
    ∀ n,n≤q ∨ 0<service → (∀i<n,jobRunning R (run R η s i)) → let y:=run R η s n;let pos:=u.cpu.coinPos+(y.coinPos-s.coinPos)
      (∀i<n,∀dst,let x:=run R η s i;R[x.pc]?=some (.coin dst) → ω (u.cpu.coinPos+(x.coinPos-s.coinPos))=η x.coinPos) ∧
      seen pos id=y.coinPos ∧ ∀ j≠id,seen pos j=seen u.cpu.coinPos j := by
  intro L loc seen tick reach id η u s q service bg reached pc one zero empty flag quota svc bank fit saved marks data counter draw n budget live
  have link: ∀ l,Linked L (loc l) (block R cap slice loc l) := (linked R cap slice).2
  obtain ⟨d1,b1,z,h1,t1,p1,i1⟩:=enter R cap slice L loc ω u link pc false flag one (by omega)
  obtain ⟨words,q1,c1,f1⟩:=loadValues u d1 s z i1 zero saved (t1.input.trans empty)
  have high:128≤ sourceMarks R bg := by simp [sourceMarks]
  have m1: Match R bg u d1 s s := ⟨fun i hi=>(f1 _ (by simp;omega)).trans (marks i hi),fun a=>by rw [c1];exact data a,fun j _ a=>by rw [c1],
    fun r hr=>f1 r (by obtain ⟨l,range,notIn,_⟩:=hr;simp at notIn ⊢;omega),t1.input.trans empty,t1.output,by simpa using t1.coins⟩
  have advance (d : BankConfig w) (t : ℕ) (rd : reach d) (openNow : ¬BankCompleted L (bankRun L ω d t)) : reach (bankRun L ω d t) := by
    obtain ⟨i,hi⟩:=rd;exact ⟨t+i,hostMoves L _ last ω _ i op d hi t openNow⟩
  have rd1:reach d1 := t1.reached ▸ advance u b1 reached (by rw [t1.reached];exact tickNotBlocked R cap slice L loc link _ p1)
  exact acquire core R cap slice L loc ω η link u d1 s s.input q service bg p1 m1 words (q1.trans quota) svc bank one zero fit n budget live reach rd1 advance seen id counter draw
