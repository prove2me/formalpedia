-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_round_credit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:37:42.950864+00:00
-- url     : https://prove2.me/submissions/1a97af39-b508-4d5f-a46f-f9c1d0f8f853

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
private def before : BankProgram := [copy Reg.newLength 3,.core (.add Reg.tmp Reg.age Reg.one),.core (.add Reg.tmp Reg.tmp Reg.tmp)]
private theorem grant {w} (R : Program) (cap slice : ℕ) (L : BankProgram) (loc : Label→ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (link : ∀ l,Linked L (loc l) (block R cap slice loc l)) (q age : ℕ) (pc : u.cpu.pc=loc .liveDone) (boot : u.cpu.mem Reg.booting=0)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (rounds : u.cpu.mem Reg.rounds=BitVec.ofNat w q)
    (a : u.cpu.mem Reg.age=BitVec.ofNat w age) (capacity : u.cpu.mem Reg.cap=BitVec.ofNat w cap)
    (fit : max q (2*(age+1))<2^(w-1)) :
    ∃ d t,t≤10 ∧ Travel L ω u d t 0 ∧ d.cpu.pc=loc .workSlice ∧ d.cells=u.cells ∧ d.cpu.mem Reg.newLength=u.cpu.mem 3 ∧
      d.cpu.mem Reg.service=BitVec.ofNat w (if (q+1)/2≤age+1 then cap else 0) ∧
      ∀r,r∉([24,35,109]:List ℕ) → d.cpu.mem r=u.cpu.mem r := by
  obtain ⟨d1,b1,h1,t1,p1,i1⟩:=testJump (ω:=ω) u _ Reg.booting Reg.one 0 1 (loc .round) (loc .bootNext) pc (link .liveDone) boot one (by omega) (by omega)
  simp at p1
  let e:=loc .round
  let test : BankProgram:=[.core (.sub Reg.tmp Reg.tmp Reg.rounds),neg Reg.tmp (loc .noService)]
  let tail : BankProgram:=[copy Reg.service Reg.cap,jump (loc .workSlice)]
  have lk: Linked L e (before++(test++tail)) := link .round
  obtain ⟨d2,t2,p2,i2⟩:=straightTrip L ω before e d1 p1 (prefixLink lk) (by decide)
  rw [i1] at i2
  have rd2 (r : ℕ) : d2.cpu.mem r=(execute ((vi u).write Reg.tmp (0-1)) before).mem r := congrArg (fun b:Image w=>b.mem r) i2
  have pow : d2.cpu.mem Reg.tmp=BitVec.ofNat w (2*(age+1)) := by
    rw [rd2];simp [execute,before,execLine,copy,Image.write,Reg.tmp,Reg.newLength,Reg.age,Reg.one,vi,view] at a one ⊢
    rw [a,one];change (BitVec.ofNat w age+BitVec.ofNat w 1)+(BitVec.ofNat w age+BitVec.ofNat w 1)=_;rw [BitVec.ofNat_add_ofNat,BitVec.ofNat_add_ofNat,Nat.two_mul]
  have keep2 (r : ℕ) (ht:r≠Reg.tmp) (hn:r≠Reg.newLength) : d2.cpu.mem r=u.cpu.mem r := by rw [rd2];simp [execute,before,execLine,copy,Image.write,ht,hn,vi,view]
  have ln : d2.cpu.mem Reg.newLength=u.cpu.mem 3 := by rw [rd2];simp [execute,before,execLine,copy,Image.write,Reg.tmp,Reg.newLength,Reg.zero,vi,view] at zero ⊢;simp_all
  have lt:=prefixLink (suffixLink lk)
  obtain ⟨d3,t3,p3,i3⟩:=subBranch (ω:=ω) d2 (e+3) Reg.tmp Reg.rounds (2*(age+1)) q (loc .noService) p2 (lt 0 (by change 0<2;decide)) (lt 1 (by change 1<2;decide)) pow ((keep2 _ (by decide) (by decide)).trans rounds) (by omega) (by omega)
  have tr:Travel L ω u d3 (b1+3+2) 0 := (t1.then t2).then t3
  have c3 : d3.cells=u.cells := (congrArg Image.cells i3).trans (congrArg Image.cells i2)
  have keep3 (r : ℕ) (ht:r≠Reg.tmp) (hn:r≠Reg.newLength) := (viRead i3 r ht).trans (keep2 r ht hn)
  have ln3 := (viRead i3 _ (by decide : Reg.newLength≠Reg.tmp)).trans ln
  have z3 : d3.cpu.mem Reg.zero=0 := (keep3 _ (by decide) (by decide)).trans zero
  by_cases less:2*(age+1)<q
  · rw [if_pos less] at p3
    obtain ⟨d,t,p,i⟩:=blockTrip L ω [clear Reg.service] _ (loc .workSlice) d3 p3 (link .noService) (by decide)
    refine ⟨_,_,by change b1+3+2+2≤10;omega,tr.then t,p,(congrArg Image.cells i).trans c3,?_,?_,?_⟩
    · change (vi d).mem Reg.newLength=_;rw [i];simpa [execute,execLine,clear,copy,Image.write,Reg.service,Reg.newLength,vi,view] using ln3
    · change (vi d).mem Reg.service=_;rw [i,if_neg (by omega)];simp [execute,execLine,clear,copy,Image.write,vi,view,z3]
    · intro r hr;simp at hr;change (vi d).mem r=_;rw [i];simpa [execute,execLine,clear,copy,Image.write,Reg.service,hr.2.2,vi,view] using keep3 r hr.1 hr.2.1
  · rw [if_neg less] at p3
    obtain ⟨d,t,p,i⟩:=blockTrip L ω [copy Reg.service Reg.cap] _ (loc .workSlice) d3 p3 (suffixLink (suffixLink lk)) (by decide)
    refine ⟨_,_,by change b1+3+2+2≤10;omega,tr.then t,p,(congrArg Image.cells i).trans c3,?_,?_,?_⟩
    · change (vi d).mem Reg.newLength=_;rw [i];simpa [execute,execLine,copy,Image.write,Reg.service,Reg.newLength,vi,view] using ln3
    · change (vi d).mem Reg.service=_;rw [i,if_pos (by omega)];simp [execute,execLine,copy,Image.write,vi,view,z3,(keep3 _ (by decide : Reg.cap≠Reg.tmp) (by decide : Reg.cap≠Reg.newLength)).trans capacity]
    · intro r hr;simp at hr;change (vi d).mem r=_;rw [i];simpa [execute,execLine,copy,Image.write,Reg.service,hr.2.2,vi,view] using keep3 r hr.1 hr.2.1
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

theorem solution (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) :
    let L:=program R cap slice;let loc:=address R cap slice
    (∀ (u : BankConfig w) (s : ReplayController),u.cpu.pc=loc .liveDone → u.cpu.mem Reg.booting=0 →
      u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.mem Reg.rounds=BitVec.ofNat w (phaseLength s.baseSize) →
      u.cpu.mem Reg.age=BitVec.ofNat w s.age → u.cpu.mem Reg.cap=BitVec.ofNat w cap →
      max (phaseLength s.baseSize) (2*(s.age+1))<2^(w-1) →
      ∃ t≤10,let d:=bankRun L ω u t;d.cpu.pc=loc .workSlice ∧ d.cpu.mem Reg.newLength=u.cpu.mem 3 ∧
        d.cpu.mem Reg.service=BitVec.ofNat w (s.quota cap) ∧ (∀ r,r∉([24,35,109]:List ℕ) → d.cpu.mem r=u.cpu.mem r) ∧
        d.cells=u.cells ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
        ∀j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card) ∧
    (∀u:BankConfig w,u.cpu.pc=loc .initSlice → u.cpu.mem Reg.initReady=1 → u.cpu.mem Reg.one=1 → 2<2^(w-1) →
      ∃ t≤3,let d:=bankRun L ω u t;d.cpu.pc=loc .serve ∧ (∀r≠Reg.tmp,d.cpu.mem r=u.cpu.mem r) ∧ d.cells=u.cells ∧
        d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧ ∀j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card) := by
  intro L loc
  have link: ∀ l,Linked L (loc l) (block R cap slice loc l) := (linked R cap slice).2
  constructor
  · intro u s pc boot one zero q a c fit
    obtain ⟨d,t,h,tr,p,cells,n,credit,fr⟩:=grant R cap slice L loc ω u link _ _ pc boot one zero q a c fit
    refine ⟨t,h,?_⟩;dsimp only;rw [tr.reached];exact ⟨p,n,credit,fr,cells,tr.input,tr.output,tr.coins,tr.space⟩
  · intro u pc flag one fit
    have lk: Linked L (loc .initSlice) ([.core (.sub Reg.tmp Reg.initReady Reg.one),neg Reg.tmp (loc .initSlice+3),jump (loc .serve)]++(bgToJob++[copy Reg.remaining Reg.initQuota,jump (loc .initTick)])) := link .initSlice
    obtain ⟨d,t,h,tr,p,i⟩:=testJump (ω:=ω) u _ Reg.initReady Reg.one 1 1 (loc .initSlice+3) (loc .serve) pc (prefixLink lk) flag one (by omega) (by omega)
    refine ⟨t,h,?_⟩;dsimp only;rw [tr.reached];exact ⟨by simpa using p,fun r h=>viRead i r h,congrArg Image.cells i,tr.input,tr.output,tr.coins,tr.space⟩
