-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_service_dispatch
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:26.290166+00:00
-- url     : https://prove2.me/submissions/82ab4c30-0ed7-4765-b736-d70b6873b411

import Definitions.hex_37.hex_ed.Def_DynApproxIdx_Main_FIFOServiceImage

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

open ServiceImage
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
  | .core (.one _) | .core (.add ..) | .core (.sub ..) | .core (.mul ..) | .core (.udiv ..) | .put .. | .fetch _ (.reg _) _ | .count .. => true
  | _ => false
private def puts : BankProgram → ℕ
  | [] => 0
  | .put .. :: xs => 1+puts xs
  | _ :: xs => puts xs
private theorem exec_one {w} (L : BankProgram) (ω : ℕ → BitVec w) (s : BankConfig w) (op : BankInstr)
    (link : L[s.cpu.pc]?=some op) (valid : legal op=true) :
    let d:=bankStep L ω s
    d.cpu.pc=s.cpu.pc+1 ∧ vi d=ServiceImage.exec (vi s) op ∧
    Travel L ω s d 1 (puts [op]) := by
  have card (b x a : ℕ) : (s.cells.update (b,x) (s.cpu.mem a)).support.card≤ s.cells.support.card+1 :=
    (Finset.card_le_card (Finsupp.support_update_subset ..)).trans (Finset.card_insert_le _ _)
  have ex : bankRun L ω s 1=bankStep L ω s := rfl
  cases op with
  | core ins =>
    cases ins <;> simp [legal] at valid <;>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,step,link,List.getElem?_map,BankInstr.coreOpcode,Config.assign]
      | simp [bankStep,step,link,List.getElem?_map,BankInstr.coreOpcode,vi,LaunchImage.view,ServiceImage.exec,LaunchImage.execLine,LaunchImage.Image.write,Config.assign]
  | put b key a =>
    cases key with
    | reg x | lit x =>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,BankKey.eval,card]
      | simp [bankStep,link,vi,LaunchImage.view,ServiceImage.exec,LaunchImage.execLine,BankKey.eval]
  | fetch b key dst =>
    cases key with
    | lit => simp [legal] at valid
    | reg r =>
      refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
      | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,Config.assign]
      | simp [bankStep,link,vi,LaunchImage.view,ServiceImage.exec,BankKey.eval,Config.assign,LaunchImage.Image.write]
  | count b r =>
    refine ⟨?_,?_,ex,?_,?_,?_,?_⟩ <;> first
    | intros j hj;interval_cases j <;> simp [ex,puts,bankRun,bankStep,link,Config.assign]
    | simp [bankStep,link,vi,LaunchImage.view,ServiceImage.exec,LaunchImage.execLine,LaunchImage.Image.write,LaunchImage.Image.bankCount,bankKeys,Config.assign]
  | _ => simp [legal] at valid
private theorem straightTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (ops : BankProgram) (e : ℕ) (s : BankConfig w)
    (pc : s.cpu.pc=e) (link : Linked L e ops) (valid : ∀ op∈ops,legal op=true) :
    ∃ d, Travel L ω s d ops.length (puts ops) ∧ d.cpu.pc=e+ops.length ∧ vi d=ServiceImage.runOps (vi s) ops := by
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
    change vi v=ServiceImage.runOps (ServiceImage.exec (vi s) op) ops
    exact vm.trans (congrArg (fun z => ServiceImage.runOps z ops) di)
private theorem blockTrip {w} (L : BankProgram) (ω : ℕ → BitVec w) (ops : BankProgram) (e leave : ℕ) (s : BankConfig w)
    (pc : s.cpu.pc=e) (link : Linked L e (ops++[jump leave])) (valid : ∀ op∈ops,legal op=true) :
    ∃ d, Travel L ω s d (ops.length+1) (puts ops) ∧ d.cpu.pc=leave ∧ vi d=ServiceImage.runOps (vi s) ops := by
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
open LaunchImage ServiceImage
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
private theorem probe {w} (L : BankProgram) (loc : Label→ℕ) (R : Program) (cap slice : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (link : Linked L (loc .serve) (block R cap slice loc .serve)) (pc : u.cpu.pc=loc .serve)
    (service cursor limit head tail : ℕ) (svc : u.cpu.mem Reg.service=BitVec.ofNat w service) (one : u.cpu.mem Reg.one=1)
    (cur : u.cpu.mem Reg.snapCursor=BitVec.ofNat w cursor) (lim : u.cpu.mem Reg.snapLimit=BitVec.ofNat w limit)
    (hd : u.cpu.mem Reg.head=BitVec.ofNat w head) (tl : u.cpu.mem Reg.tail=BitVec.ofNat w tail)
    (fit : max 1 (max service (max cursor (max limit (max head tail))))<2^(w-1)) :
    ∃ d t z,t≤7 ∧ Travel L ω u d t 0 ∧ d.cpu.pc=loc (select service cursor limit head tail) ∧ vi d=(vi u).write Reg.tmp z := by
  let e:=loc .serve
  have op0:=link 0 (by change 0<7;decide);have op1:=link 1 (by change 1<7;decide)
  have op2:=link 2 (by change 2<7;decide);have op3:=link 3 (by change 3<7;decide)
  have op4:=link 4 (by change 4<7;decide);have op5:=link 5 (by change 5<7;decide)
  have op6:=link 6 (by change 6<7;decide)
  obtain ⟨d1,t1,p1,i1⟩:=subBranch (ω:=ω) u e Reg.service Reg.one service 1 (loc .sweep) pc op0 op1 svc one (by omega) (by omega)
  by_cases zero : service=0
  · subst service;exact ⟨_,2,_,by decide,t1,by simpa [select] using p1,i1⟩
  simp only [if_neg (show ¬service<1 by omega)] at p1
  have same1 (r : ℕ) (ne : r≠Reg.tmp) : d1.cpu.mem r=u.cpu.mem r := by change (vi d1).mem r=_;rw [i1];simp [Image.write,ne,vi,view]
  obtain ⟨d2,t2,p2,i2⟩:=subBranch (ω:=ω) d1 (e+2) Reg.snapCursor Reg.snapLimit cursor limit (loc .fromSnapshot) p1 op2 op3
    ((same1 _ (by decide)).trans cur) ((same1 _ (by decide)).trans lim) (by omega) (by omega)
  rw [i1,write_twice] at i2
  by_cases sn : cursor<limit
  · exact ⟨_,4,_,by decide,t1.then t2,by simpa [select,zero,sn] using p2,i2⟩
  simp only [if_neg sn] at p2
  have same2 (r : ℕ) (ne : r≠Reg.tmp) : d2.cpu.mem r=u.cpu.mem r := by change (vi d2).mem r=_;rw [i2];simp [Image.write,ne,vi,view]
  obtain ⟨d3,t3,p3,i3⟩:=subBranch (ω:=ω) d2 (e+4) Reg.head Reg.tail head tail (loc .fromQueue) p2 op4 op5
    ((same2 _ (by decide)).trans hd) ((same2 _ (by decide)).trans tl) (by omega) (by omega)
  rw [i2,write_twice] at i3
  by_cases qu : head<tail
  · exact ⟨_,6,_,by decide,(t1.then t2).then t3,by simpa [select,zero,sn,qu] using p3,i3⟩
  simp only [if_neg qu] at p3
  have t4:=jumpTrip L ω d3 (e+6) (loc .sweep) p3 op6
  exact ⟨_,7,_,by decide,((t1.then t2).then t3).then t4,by simp [go,select,zero,sn,qu],i3⟩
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
private theorem issue {w} {L} {ω : ℕ→BitVec w} (s : BankConfig w) (loc : Label→ℕ) (R : Program) (cap slice : ℕ) (bg : Fin 3)
    (pc : s.cpu.pc=loc .issue) (link : Linked L (loc .issue) (block R cap slice loc .issue)) (fit : 2<2^(w-1))
    (back : s.cpu.mem Reg.background=BitVec.ofNat w bg.val) (one : s.cpu.mem Reg.one=1) :
    ∃ d t z,t≤7 ∧ Travel L ω s d t 0 ∧ d.cpu.pc=loc (.jobImage bg) ∧ vi d=(runOps (vi s) issueOps).write Reg.tmp z := by
  change Linked L (loc .issue) (issueOps++choose Reg.background loc Label.jobImage) at link
  obtain ⟨d,tr,p,i⟩:=straightTrip L ω issueOps _ s pc (prefixLink link) (by decide)
  have keep (r : ℕ) (n1 : r≠Reg.rawLeft) (n2 : r≠Reg.service) : d.cpu.mem r=s.cpu.mem r := by
    change (vi d).mem r=_;rw [i];simp [runOps,issueOps,ServiceImage.exec,execLine,dec,clear,copy,Image.write,n1,n2,vi,view]
  obtain ⟨v,t,z,ht,tv,pv,iv⟩:=chooseTrip L ω d _ Reg.background loc Label.jobImage bg p (suffixLink link) fit ((keep _ (by decide) (by decide)).trans back) ((keep _ (by decide) (by decide)).trans one)
  exact ⟨_,_,_,by change 2+t≤7;omega,tr.then tv,pv,by rw [iv,i]⟩
private theorem snapshotRun {w} {L} {ω : ℕ→BitVec w} (u : BankConfig w) (loc : Label→ℕ) (R : Program) (cap slice : ℕ)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (i s n : ℕ) (pc : u.cpu.pc=loc .fromSnapshot)
    (ri : u.cpu.mem Reg.snapCursor=BitVec.ofNat w i) (rs : u.cpu.mem Reg.scale=BitVec.ofNat w s) (rn : u.cpu.mem Reg.baseLength=BitVec.ofNat w n)
    (fit : max i (max s n)<2^(w-1)) :
    ∃ d t,t≤15 ∧ Travel L ω u d t 0 ∧ d.cpu.pc=loc .issue ∧ vi d=snapshot (vi u) i s n := by
  obtain ⟨d1,b1,h1,t1,p1,i1⟩:=testJump (ω:=ω) u _ Reg.snapCursor Reg.scale i s (loc .snapshotIns) (loc .snapshotDel) pc (link .fromSnapshot) ri rs (by omega) (by omega)
  by_cases ins : i<s
  · rw [if_pos ins] at p1
    have li : Linked L (loc .snapshotIns) (insertOps++[.core (.sub Reg.tmp Reg.snapCursor Reg.baseLength),neg Reg.tmp (loc .snapshotLetter),jump (loc .snapshotZero)]) := link .snapshotIns
    obtain ⟨d2,t2,p2,i2⟩:=straightTrip L ω insertOps _ d1 p1 (prefixLink li) (by decide)
    have frame (r : ℕ) (nt:r≠Reg.tmp) (n1:r≠Reg.tag) (n2:r≠Reg.position) (n3:r≠Reg.headerLeft) : d2.cpu.mem r=u.cpu.mem r := by
      change (vi d2).mem r=_;rw [i2,i1];simp [runOps,insertOps,ServiceImage.exec,execLine,clear,copy,Image.write,nt,n1,n2,n3,vi,view]
    obtain ⟨d3,b3,h3,t3,p3,i3⟩:=testJump (ω:=ω) d2 _ Reg.snapCursor Reg.baseLength i n (loc .snapshotLetter) (loc .snapshotZero) p2 (suffixLink li) ((frame _ (by decide) (by decide) (by decide) (by decide)).trans ri) ((frame _ (by decide) (by decide) (by decide) (by decide)).trans rn) (by omega) (by omega)
    rw [i2,i1] at i3
    by_cases letter : i<n
    · rw [if_pos letter] at p3
      obtain ⟨d4,t4,p4,i4⟩:=blockTrip L ω letterOps _ (loc .issue) d3 p3 (link .snapshotLetter) (by decide)
      exact ⟨_,_,by change b1+3+b3+(5+1)≤15;omega,((t1.then t2).then t3).then t4,p4,by rw [i4,i3];simp [snapshot,ins,letter]⟩
    · rw [if_neg letter] at p3
      obtain ⟨d4,t4,p4,i4⟩:=blockTrip L ω zeroOps _ (loc .issue) d3 p3 (link .snapshotZero) (by decide)
      exact ⟨_,_,by change b1+3+b3+(2+1)≤15;omega,((t1.then t2).then t3).then t4,p4,by rw [i4,i3];simp [snapshot,ins,letter]⟩
  · rw [if_neg ins] at p1
    obtain ⟨d2,t2,p2,i2⟩:=blockTrip L ω delOps _ (loc .issue) d1 p1 (link .snapshotDel) (by decide)
    exact ⟨_,_,by change b1+(4+1)≤15;omega,t1.then t2,p2,by rw [i2,i1];simp [snapshot,ins]⟩
private theorem queueRun {w} {L} {ω : ℕ→BitVec w} (u : BankConfig w) (loc : Label→ℕ) (R : Program) (cap slice : ℕ)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (pc : u.cpu.pc=loc .fromQueue)
    (zero : u.cpu.mem Reg.zero=0) (one : u.cpu.mem Reg.one=1)
    (valid : let tag:=(queueRead u.cells queueBank (u.cpu.mem Reg.head).toNat).tag;tag=0 ∨ tag=1)
    (fit : 2<2^(w-1)) :
    ∃ d t,t≤15 ∧ Travel L ω u d t 3 ∧ d.cpu.pc=loc .issue ∧ vi d=dequeue (vi u) := by
  have lc : Linked L (loc .fromQueue) (popQueue++[.core (.sub Reg.tmp Reg.tag Reg.one),neg Reg.tmp (loc .queueIns),jump (loc .queueDel)]) := link .fromQueue
  obtain ⟨d1,t1,p1,i1⟩:=straightTrip L ω popQueue _ u pc (prefixLink lc) (by decide)
  let tag:=(queueRead u.cells queueBank (u.cpu.mem Reg.head).toNat).tag
  have tagData : (runOps (vi u) popQueue).mem Reg.tag=tag := by
    change (runOps (vi u) popQueue).mem 16=u.cells (4,(u.cpu.mem 64).toNat)
    simp [runOps,popQueue,queuePop,BankInstr.offsetRegs,Instr.offsetRegs,BankKey.offsetRegs,ServiceImage.exec,execLine,copy,Image.write,vi,view,Reg.queueBase,Reg.zero,Reg.tag,Reg.letter,Reg.position,zero]
  have keep : (runOps (vi u) popQueue).mem Reg.one=1 := by
    simp [runOps,popQueue,queuePop,BankInstr.offsetRegs,Instr.offsetRegs,BankKey.offsetRegs,ServiceImage.exec,execLine,copy,Image.write,vi,view,Reg.queueBase,Reg.zero,Reg.tag,Reg.letter,Reg.position,Reg.one] at one ⊢;exact one
  have rd : d1.cpu.mem Reg.tag=tag := (congrArg (fun b : Image w=>b.mem Reg.tag) i1).trans tagData
  have ro : d1.cpu.mem Reg.one=1 := (congrArg (fun b : Image w=>b.mem Reg.one) i1).trans keep
  have nz : (1:BitVec w)≠0 := by intro h;have z:=congrArg BitVec.toNat h;cases w <;> simp_all
  rcases valid with ins|del
  · obtain ⟨d2,b2,h2,t2,p2,i2⟩:=testJump (ω:=ω) d1 _ Reg.tag Reg.one 0 1 (loc .queueIns) (loc .queueDel) p1 (suffixLink lc) (rd.trans ins) ro (by omega) (by omega)
    simp only [Nat.zero_lt_one,if_true] at p2
    obtain ⟨d3,t3,p3,i3⟩:=blockTrip L ω [copy Reg.headerLeft Reg.three] _ (loc .issue) d2 p2 (link .queueIns) (by decide)
    refine ⟨_,_,by change 10+b2+2≤15;omega,(t1.then t2).then t3,p3,?_⟩
    rw [i3,i2,i1];simp [dequeue,tagData,show tag=0 from ins]
  · obtain ⟨d2,b2,h2,t2,p2,i2⟩:=testJump (ω:=ω) d1 _ Reg.tag Reg.one 1 1 (loc .queueIns) (loc .queueDel) p1 (suffixLink lc) (rd.trans del) ro (by omega) (by omega)
    simp only [Nat.lt_irrefl,if_false] at p2
    obtain ⟨d3,t3,p3,i3⟩:=blockTrip L ω [copy Reg.headerLeft Reg.two] _ (loc .issue) d2 p2 (link .queueDel) (by decide)
    refine ⟨_,_,by change 10+b2+2≤15;omega,(t1.then t2).then t3,p3,?_⟩
    rw [i3,i2,i1];simp [dequeue,tagData,show tag=1 from del,nz,show w≠0 by rintro rfl;norm_num at fit]
private def Prepared {w} (a : Image w) (x : QueueSlot w) : Prop :=
  a.mem Reg.tag=x.tag ∧ a.mem Reg.position=x.pos ∧ (x.tag=0 → a.mem Reg.letter=x.letter) ∧
  a.mem Reg.headerLeft=(if x.tag=0 then 3 else 2)
private def stable (r : ℕ) : Prop := r ∉ ([16,17,18,20,21,24,25,64,68,69,70,98,109]:List ℕ)
private theorem snapRead {w} (a : Image w) (i s n : ℕ) (nz : w≠0) (one : a.mem Reg.one=1) (zero : a.mem Reg.zero=0)
    (two : a.mem Reg.two=2) (three : a.mem Reg.three=3) (cur : a.mem Reg.snapCursor=BitVec.ofNat w i)
    (base : a.mem Reg.baseLength=BitVec.ofNat w n) :
    let b:=snapshot a i s n
    Prepared b (snapshotSlot a i s n) ∧ b.cells=a.cells ∧ b.mem Reg.snapCursor=BitVec.ofNat w (i+1) ∧
    (∀r, stable r → b.mem r=a.mem r) ∧ b.mem Reg.head=a.mem Reg.head ∧ b.mem Reg.service=a.mem Reg.service := by
  have conv : (BitVec.ofNat w i+BitVec.ofNat w i+2)=BitVec.ofNat w (2*i+2) := by rw [BitVec.ofNat_add_ofNat,Nat.two_mul];exact BitVec.ofNat_add_ofNat _ 2
  have succI : BitVec.ofNat w i+1=BitVec.ofNat w (i+1) := BitVec.ofNat_add_ofNat _ 1
  have addptr : BitVec.ofNat w (2*i+2)+a.mem Reg.nextText=a.mem Reg.nextText+BitVec.ofNat w (2*i+2) := add_comm _ _
  have addr : i+i+2+(a.mem 91).toNat=(a.mem 91).toNat+(2*i+2) := by omega
  have facts:=And.intro one (And.intro zero (And.intro two (And.intro three (And.intro cur base))))
  simp [Reg.one,Reg.zero,Reg.two,Reg.three,Reg.snapCursor,Reg.baseLength] at facts
  rcases facts with ⟨o,z,tw,th,c,ba⟩
  by_cases ins : i<s <;> by_cases char : i<n <;>
    simp [Prepared,snapshot,snapshotSlot,ins,char,runOps,insertOps,letterOps,zeroOps,delOps,exec,execLine,Image.write,clear,copy,inc,
      Reg.tag,Reg.letter,Reg.position,Reg.headerLeft,Reg.one,Reg.zero,Reg.two,Reg.three,Reg.snapCursor,Reg.baseLength,Reg.ptr,Reg.nextText,Reg.tmp,Reg.head,Reg.service,
      o,z,tw,th,c,ba,nz,conv,succI,addptr,addr] <;>
    repeat' apply And.intro <;> first | exact succI | (congr 3 <;> omega) | (intro r hr; simp [stable] at hr; simp_all [Reg.nextText])
private theorem queueReadback {w} (a : Image w) (nz : w≠0) (one : a.mem Reg.one=1) (zero : a.mem Reg.zero=0)
    (two : a.mem Reg.two=2) (three : a.mem Reg.three=3) (qo : a.mem (Reg.queueBase+2)=1) (qz : a.mem (Reg.queueBase+3)=0) :
    let b:=dequeue a;let head:=(a.mem Reg.head).toNat;let x:=queueRead a.cells queueBank head
    Prepared b x ∧ b.cells=queueWrite a.cells queueBank head default ∧ b.mem Reg.head=a.mem Reg.head+1 ∧
    (∀r, stable r → b.mem r=a.mem r) ∧ b.mem Reg.snapCursor=a.mem Reg.snapCursor ∧ b.mem Reg.service=a.mem Reg.service := by
  simp [Reg.queueBase] at qo qz
  have hs:=And.intro one (And.intro zero (And.intro two three));simp [Reg.one,Reg.zero,Reg.two,Reg.three] at hs
  rcases hs with ⟨o,z,tw,th⟩
  by_cases ins : a.cells (4,(a.mem 64).toNat)=0#w <;>
    simp [Prepared,dequeue,runOps,popQueue,queuePop,queueRead,queueWrite,BankInstr.offsetRegs,Instr.offsetRegs,BankKey.offsetRegs,ServiceImage.exec,execLine,copy,Image.write,
      Reg.queueBase,Reg.zero,Reg.one,Reg.two,Reg.three,Reg.tag,Reg.letter,Reg.position,Reg.headerLeft,Reg.tmp,Reg.head,Reg.service,Reg.snapCursor,queueBank,qo,qz,o,z,tw,th,ins] <;>
    repeat' apply And.intro <;> first | rfl | (intro r hr;simp [stable] at hr;simp_all)
private theorem issueRead {w} {d : BankConfig w} {a : Image w} {z : BitVec w} (eq : vi d=(runOps a issueOps).write Reg.tmp z)
    {x : QueueSlot w} (prep : Prepared a x) (q : ℕ) (pos : 0<q) (svc : a.mem Reg.service=BitVec.ofNat w q)
    (one : a.mem Reg.one=1) (zero : a.mem Reg.zero=0) :
    Staged d x q ∧ d.cells=a.cells ∧ (∀ r,stable r → d.cpu.mem r=a.mem r) ∧
      d.cpu.mem Reg.head=a.mem Reg.head ∧ d.cpu.mem Reg.snapCursor=a.mem Reg.snapCursor := by
  have sub : BitVec.ofNat w q-1=BitVec.ofNat w (q-1) := by
    conv_lhs => lhs;rw [show q=q-1+1 by omega,←BitVec.ofNat_add_ofNat]
    simp
  obtain ⟨ta,po,le,hl⟩:=prep
  have rd (r : ℕ) : d.cpu.mem r=((runOps a issueOps).write Reg.tmp z).mem r := congrArg (fun b:Image w=>b.mem r) eq
  have cells : d.cells=a.cells := congrArg (fun b:Image w=>b.cells) eq
  unfold Staged;constructor
  · simp only [rd];simp [runOps,issueOps,ServiceImage.exec,execLine,dec,clear,copy,Image.write,Reg.tmp,Reg.tag,Reg.position,Reg.letter,Reg.headerLeft,Reg.rawLeft,Reg.service,Reg.zero,Reg.one] at ta po le hl zero one svc ⊢
    exact ⟨ta,po,le,hl,by simp [zero],by rw [one,svc];exact sub⟩
  · refine ⟨cells,?_,?_,?_⟩
    · intro r hr;simp [stable] at hr;rw [rd];simp_all [runOps,issueOps,ServiceImage.exec,execLine,dec,clear,copy,Image.write,Reg.tmp,Reg.rawLeft,Reg.service]
    all_goals rw [rd];simp [runOps,issueOps,ServiceImage.exec,execLine,dec,clear,copy,Image.write,Reg.tmp,Reg.rawLeft,Reg.service,Reg.head,Reg.snapCursor]
private theorem preparedIssue {w} {L} {ω : ℕ→BitVec w} (u v : BankConfig w) (loc : Label→ℕ) (R : Program) (cap slice : ℕ)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) {t extra q} (tr : Travel L ω u v t extra)
    (p : v.cpu.pc=loc .issue) {x : QueueSlot w} (prep : Prepared (vi v) x) (qpos : 0<q) (svc : v.cpu.mem Reg.service=BitVec.ofNat w q)
    (bg : Fin 3) (bd : v.cpu.mem Reg.background=BitVec.ofNat w bg.val) (one : v.cpu.mem Reg.one=1)
    (zero : v.cpu.mem Reg.zero=0) (fit : 2<2^(w-1)) :
    ∃ d b,b≤7 ∧ Travel L ω u d (t+b) extra ∧ d.cpu.pc=loc (.jobImage bg) ∧ Staged d x q ∧ d.cells=v.cells ∧
      (∀r,stable r → d.cpu.mem r=v.cpu.mem r) ∧ d.cpu.mem Reg.head=v.cpu.mem Reg.head ∧ d.cpu.mem Reg.snapCursor=v.cpu.mem Reg.snapCursor := by
  obtain ⟨d,b,z,h,tr2,p2,i2⟩:=issue (ω:=ω) v loc R cap slice bg p (link .issue) fit bd one
  obtain ⟨st,c,k,hd,sc⟩:=issueRead i2 prep q qpos svc one zero
  exact ⟨d,b,h,(tr.then tr2).cast rfl (by omega),p2,st,c,k,hd,sc⟩

theorem solution (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (bg : Fin 3) (q i limit s n h tail : ℕ) (pc : u.cpu.pc=address R cap slice .serve)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (two : u.cpu.mem Reg.two=2) (three : u.cpu.mem Reg.three=3)
    (qo : u.cpu.mem (Reg.queueBase+2)=1) (qz : u.cpu.mem (Reg.queueBase+3)=0)
    (back : u.cpu.mem Reg.background=BitVec.ofNat w bg.val) (svc : u.cpu.mem Reg.service=BitVec.ofNat w q)
    (cur : u.cpu.mem Reg.snapCursor=BitVec.ofNat w i) (lim : u.cpu.mem Reg.snapLimit=BitVec.ofNat w limit)
    (scale : u.cpu.mem Reg.scale=BitVec.ofNat w s) (base : u.cpu.mem Reg.baseLength=BitVec.ofNat w n)
    (hd : u.cpu.mem Reg.head=BitVec.ofNat w h) (tl : u.cpu.mem Reg.tail=BitVec.ofNat w tail)
    (slot : h<tail → let tag:=(queueRead u.cells queueBank h).tag;tag=0 ∨ tag=1)
    (fit : max 2 (max q (max i (max limit (max s (max n (max h tail))))))<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice
    ∃ t≤29,let d:=bankRun L ω u t
      Dispatch loc u d bg q i limit s n h tail ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      ∀ j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card+3 := by
  intro L loc
  have link: ∀ l,Linked L (loc l) (block R cap slice loc l) := (linked R cap slice).2
  obtain ⟨d1,b1,z1,h1,t1,p1,i1⟩:=probe L loc R cap slice ω u (link .serve) pc q i limit h tail svc one cur lim hd tl (by omega)
  have keep (r : ℕ) (ne : r≠Reg.tmp) : d1.cpu.mem r=u.cpu.mem r := viRead i1 r ne
  have c1 : d1.cells=u.cells := congrArg (fun a:Image w=>a.cells) i1
  have done (d : BankConfig w) (t extra : ℕ) (bt : t≤29) (be : extra≤3) (tr : Travel L ω u d t extra) (ans : Dispatch loc u d bg q i limit s n h tail) :
      ∃ t≤29,let d:=bankRun L ω u t;Dispatch loc u d bg q i limit s n h tail ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      ∀ j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card+3 := by
    refine ⟨t,bt,?_⟩;dsimp only;rw [tr.reached];exact ⟨ans,tr.input,tr.output,tr.coins,fun j hj => le_trans (tr.space j hj) (by omega)⟩
  have idle (no : ¬(0<q ∧ i<limit)) (empty : ¬(0<q ∧ limit ≤ i ∧ h<tail)) (sel : select q i limit h tail=.sweep) : Dispatch loc u d1 bg q i limit s n h tail := by
    simp only [Dispatch,if_neg no,if_neg empty,not_or_intro no empty,if_false]
    refine ⟨⟨by rwa [sel] at p1,keep⟩,c1,(keep _ (by decide)).trans hd,(keep _ (by decide)).trans cur,?_⟩
    intro r nr;exact keep r (by intro eq;subst r;apply nr;decide)
  by_cases qz0 : q=0
  · exact done _ _ _ (by omega) (by decide) t1 (idle (by omega) (by omega) (by simp [select,qz0]))
  have pos : 0<q := by omega
  have nz : w≠0 := by rintro rfl;norm_num at fit
  have headBound : h<2^w := lt_of_lt_of_le (b:=2^(w-1)) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : (d1.cpu.mem Reg.head).toNat=h := by rw [keep _ (by decide),hd,BitVec.toNat_ofNat,Nat.mod_eq_of_lt headBound]
  have localSnap : snapshotSlot (vi d1) i s n=snapshotSlot (vi u) i s n := by rw [i1];simp [snapshotSlot,Image.write,Reg.nextText,Reg.tmp]
  have postFrame {v : BankConfig w} {a : Image w} (im : vi v=a) (stableA : ∀r,stable r → a.mem r=(vi d1).mem r) :
      ∀r,stable r → v.cpu.mem r=u.cpu.mem r := by
    intro r hr;exact ((congrArg (fun b:Image w=>b.mem r) im).trans (stableA r hr)).trans (keep r (by intro eq;subst r;apply hr;decide))
  by_cases sn : i<limit
  · simp [select,qz0,sn] at p1
    obtain ⟨v,b2,h2,t2,p2,im⟩:=snapshotRun (ω:=ω) d1 loc R cap slice link i s n p1 ((keep _ (by decide)).trans cur) ((keep _ (by decide)).trans scale) ((keep _ (by decide)).trans base) (by omega)
    obtain ⟨pr,cells,ci,st,he,sc⟩:=snapRead (vi d1) i s n nz ((keep _ (by decide)).trans one) ((keep _ (by decide)).trans zero) ((keep _ (by decide)).trans two) ((keep _ (by decide)).trans three) ((keep _ (by decide)).trans cur) ((keep _ (by decide)).trans base)
    have f:=postFrame im st
    have read (r:ℕ) := congrArg (fun a:Image w=>a.mem r) im
    have stage : Prepared (vi v) (snapshotSlot (vi u) i s n) := by rw [im,←localSnap];exact pr
    obtain ⟨d,b3,h3,t3,p3,st3,c3,fr3,hd3,ci3⟩:=preparedIssue u v loc R cap slice link (t1.then t2) p2 stage pos (((read _).trans sc).trans ((keep _ (by decide)).trans svc)) bg ((f _ (by unfold stable;decide)).trans back) ((f _ (by unfold stable;decide)).trans one) ((f _ (by unfold stable;decide)).trans zero) (by omega)
    apply done _ _ _ (by omega) (by decide) t3
    simp only [Dispatch,if_pos sn,And.intro pos sn,not_le_of_gt sn,and_false,if_false,if_true,true_or,show ¬(0<q ∧ limit ≤ i ∧ h<tail) by omega]
    exact ⟨⟨p3,st3⟩,c3.trans ((congrArg Image.cells im).trans (cells.trans c1)),hd3.trans ((read _).trans (he.trans ((keep _ (by decide)).trans hd))),ci3.trans ((read _).trans ci),fun r hr => (fr3 r hr).trans (f r hr)⟩
  · by_cases que : h<tail
    · simp [select,qz0,sn,que] at p1
      obtain ⟨v,b2,h2,t2,p2,im⟩:=queueRun (ω:=ω) d1 loc R cap slice link p1 ((keep _ (by decide)).trans zero) ((keep _ (by decide)).trans one) (by rw [c1,hw];exact slot que) (by omega)
      obtain ⟨pr,cells,he,st,ci,sc⟩:=queueReadback (vi d1) nz ((keep _ (by decide)).trans one) ((keep _ (by decide)).trans zero) ((keep _ (by decide)).trans two) ((keep _ (by decide)).trans three) ((keep _ (by decide)).trans qo) ((keep _ (by decide)).trans qz)
      have f:=postFrame im st
      have read (r:ℕ) := congrArg (fun a:Image w=>a.mem r) im
      have stage : Prepared (vi v) (queueRead u.cells queueBank h) := by rw [im,←hw,←c1];exact pr
      obtain ⟨d,b3,h3,t3,p3,st3,c3,fr3,hd3,ci3⟩:=preparedIssue u v loc R cap slice link (t1.then t2) p2 stage pos (((read _).trans sc).trans ((keep _ (by decide)).trans svc)) bg ((f _ (by unfold stable;decide)).trans back) ((f _ (by unfold stable;decide)).trans one) ((f _ (by unfold stable;decide)).trans zero) (by omega)
      apply done _ _ _ (by omega) (by decide) t3
      have nh : ¬(0<q ∧ i<limit) := by omega
      have yes : 0<q ∧ limit ≤ i ∧ h<tail := by omega
      simp only [Dispatch,if_neg sn,if_neg nh,if_pos yes,if_pos (Or.inr yes : (0<q ∧ i<limit) ∨ _)]
      refine ⟨⟨p3,st3⟩,?_,?_,ci3.trans ((read _).trans (ci.trans ((keep _ (by decide)).trans cur))),fun r hr => (fr3 r hr).trans (f r hr)⟩
      · rw [c3];change (vi v).cells=_;rw [im,cells];change queueWrite d1.cells _ (d1.cpu.mem Reg.head).toNat _=_;rw [c1,hw]
      · rw [hd3];change (vi v).mem Reg.head=_;rw [im,he];change d1.cpu.mem Reg.head+1=_;rw [keep _ (by decide),hd];exact BitVec.ofNat_add_ofNat _ 1
    · exact done _ _ _ (by omega) (by decide) t1 (idle (by omega) (by omega) (by simp [select,qz0,sn,que]))
