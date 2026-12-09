-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_worker_open_log_isolation
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:44:46.086743+00:00
-- url     : https://prove2.me/submissions/30e7d3cf-448f-43cd-b53b-0ec66ed315cb

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas

open DynApproxIdx.Main DynBrooks DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

private theorem slackBudget (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w) (old now m t : ℕ)
    (current:2 ≤ now) (oldFits:old ≤ maxLen k σ) (nowFits:now ≤ maxLen k σ)
    (edited:m ≤ phaseLength old) (timer:t ≤ ((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now))) :
    (t+2)*(2*(7*2^Nat.clog 2 m)+5)<2^(w-5) :=by
  let u:=widthReq k σ;let p:=2^u
  have allFit : maxLen k σ+maxWord σ+3 ≤ p:=Nat.le_pow_clog (by decide : 1<2) _
  have five:5 ≤ 2^u:=by change 5 ≤ p;omega
  have big:3 ≤ u:=by by_contra nf;interval_cases u <;>norm_num at five
  change 12*u ≤ w at wide
  have ppos:1 ≤ p:=Nat.one_le_pow _ _ (by decide)
  have oldR:m ≤ p:=by unfold phaseLength at edited;omega
  have mFit:2^Nat.clog 2 m ≤ p:=Nat.pow_le_pow_right (by decide : 0<2) (Nat.clog_le_of_le_pow oldR)
  have nowR:now ≤ p:=by omega
  have logR:Nat.clog 2 now ≤ u:=Nat.clog_le_of_le_pow nowR
  have up:u<p:=Nat.lt_two_pow_self
  have q:(phaseLength now+1)/2 ≤ p:=by unfold phaseLength;omega
  have timer' : t ≤ p * (131072*p):=timer.trans (Nat.mul_le_mul q (Nat.mul_le_mul_left _ (by omega)))
  have grows:2^(3*u+22) ≤ 2^(w-5):=Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  rw [pow_add,mul_comm 3 u,pow_mul] at grows
  change p^3*4194304 ≤ 2^(w-5) at grows
  apply lt_of_lt_of_le _ grows
  have times: t+2 ≤ p*(131072*p)+2:=by omega
  have width:2*(7*2^Nat.clog 2 m)+5 ≤ 19*p:=by omega
  apply lt_of_le_of_lt (Nat.mul_le_mul times width)
  have p3:p ≤ p^3:=by calc p=p*1*1:=by simp
                             _ ≤ p*p*p:=Nat.mul_le_mul (Nat.mul_le_mul_left _ ppos) ppos
                             _=p^3:=by ring
  nlinarith only [p3,ppos]

private inductive Kind where
  | any | zero | one | five | base | ptr | offset | small | big | total
  deriving DecidableEq,Inhabited
private def kind (p r : ℕ) : Kind :=
  match r with
  | 0=>if 2 ≤ p then .zero else .any
  | 1=>if 1 ≤ p then .one else .any
  | 11=>if 31 ≤ p ∧ p < 144 ∨ 167 ≤ p then .ptr else .any
  | 13=>if 32 ≤ p ∧ p < 144 ∨ 168 ≤ p then .ptr else .any
  | 15=>if 33 ≤ p ∧ p < 144 ∨ 169 ≤ p then .ptr else .any
  | 16=>if 20 ≤ p ∧ p < 153 ∨ 156 ≤ p then .ptr else .any
  | 17=>if 21 ≤ p ∧ p < 153 ∨ 157 ≤ p then .ptr else .any
  | 18=>if 22 ≤ p ∧ p < 153 ∨ 158 ≤ p then .ptr else .any
  | 19=>if 19 ≤ p ∧ p < 152 then .offset else .any
  | 20=>if 18 ≤ p ∧ p ≤ 151 then .small else .big
  | 21=>.total
  | 22=>.base
  | 23=>.base
  | 24=>if p=149 ∨ p=150 then .base else .any
  | 25=>.base
  | 26=>.base
  | 27=>if p<13 then .ptr else .any
  | 30=>if p<13 then .five else .any
  | _=>.any
private def bounded : Kind→Bool
  | .one|.five|.small|.big|.total=>true
  | _=>false
private def plus (l r : Kind) : Kind :=
  if r=.zero then l else if l=.zero then r else
  if l=.base ∧ r=.offset then .ptr else
  if (l=.base ∨ l=.ptr) ∧ bounded r then .ptr else
  if l=.offset ∧ bounded r then .offset else
  if l=.small ∧ r=.small then .big else .any
private def covers (x y : Kind) : Bool:=
  decide (x=y ∨ y=.any ∨ x=.base ∧ y=.ptr ∨ x=.zero ∧ y=.offset ∨ x=.small ∧ y=.big)
private def nextPC (pc : ℕ) (take : Bool) : Instr→ℕ
  | .jmp dst=>dst
  | .bltz _ dst=>if take then dst else pc+1
  | .read _|.halt=>pc
  | _=>pc+1
private def writes : Instr→Option ℕ
  | .one i | .add i _ _ | .sub i _ _ | .udiv i _ _ | .load i _=>some i
  | _=>none
private def outputKind (pc : ℕ) : Instr→Kind
  | .one _=>.one
  | .add _ j k=>plus (kind pc j) (kind pc k)
  | .sub _ j k=>if j=k then .zero else .any
  | _=>.any
private def flow (pc : ℕ) (take : Bool) (op : Instr) (r : ℕ) : Kind :=
  if pc=16 ∧ take ∧ r=20 then .small else if writes op=some r then outputKind pc op else kind pc r
private def memPtr : Instr→Option ℕ
  | .load _ p|.store p _=>some p
  | _=>none
private def reads : Instr→List ℕ
  | .one i | .read i=>[i]
  | .add i j k | .sub i j k | .udiv i j k=>[i,j,k]
  | .load i p | .store i p=>[i,p]
  | .bltz i _=>[i]
  | .jmp _=>[]
  | _=>[31]
private def Checked (pc : ℕ) (op : Instr) (take : Bool) : Prop:=
  let after:=nextPC pc take op
  after<281 ∧ (∀ r : Fin 31, covers (flow pc take op r) (kind after r)) ∧
  (∀ r∈(memPtr op).toList,kind pc r=.ptr) ∧ (∀ r∈reads op,r<31) ∧
  (pc=16 → op=.bltz 24 18) ∧
  (after=16 → pc=15 ∧ op=.sub 24 20 21 ∧ kind pc 20=.big ∧ kind pc 21=.total)
private instance (p : ℕ) (op : Instr) (take : Bool) : Decidable (Checked p op take):=by unfold Checked;infer_instance
private def cert : Bool:=seededSnapshot.zipIdx.all fun (op,pc)=>decide (Checked pc op false ∧ Checked pc op true)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem validCert : cert=true:=by decide +kernel
private theorem checked {pc : ℕ} {op : Instr} (h : seededSnapshot[pc]?=some op) (take : Bool) : Checked pc op take:=by
  have all:=List.all_eq_true.mp validCert (op,pc) (List.mk_mem_zipIdx_iff_getElem?.mpr h)
  change decide (Checked pc op false ∧ Checked pc op true)=true at all
  cases take
  · exact (of_decide_eq_true all).1
  · exact (of_decide_eq_true all).2
private def Has {w : ℕ} (bases : List ℕ) (H D : ℕ) (tag : Kind) (v : BitVec w) : Prop:=
  match tag with
  | .any=>True
  | .zero=>v=0
  | .one=>v=1
  | .five=>v=BitVec.ofNat w 5
  | .base=>v.toNat∈bases
  | .ptr=>∃ q∈bases,q ≤ v.toNat ∧ v.toNat ≤ q+D
  | .offset=>v.toNat ≤ D
  | .small=>v.toNat ≤ H
  | .big=>v.toNat ≤ 2*H
  | .total=>v.toNat=H
private theorem loosen {w H D E : ℕ} {bs : List ℕ} {v : BitVec w} {k : Kind} (h:Has bs H D k v) (sub:D ≤ E) : Has bs H E k v:=by
  cases k <;>simp only [Has] at * <;>try assumption
  · obtain ⟨q,hq,l,u⟩:=h;exact ⟨q,hq,l,by omega⟩
  · omega
private theorem imply {w H D : ℕ} {bs : List ℕ} {v : BitVec w} {x y : Kind} (rel:covers x y) (h:Has bs H D x v) : Has bs H D y v :=by
  change decide _=true at rel
  rcases of_decide_eq_true rel with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · trivial
  · exact ⟨_,h,le_rfl,by omega⟩
  · change v=0 at h;simp [Has,h]
  · change v.toNat ≤ H at h;change v.toNat ≤ 2*H;omega
private theorem boundedWord {w H D : ℕ} {bs : List ℕ} {v : BitVec w} {k : Kind} (b:bounded k) (h:Has bs H D k v) : v.toNat ≤ 2*H+5:=by
  cases k <;>simp only [bounded,Bool.false_eq_true] at b <;>try contradiction
  all_goals simp only [Has] at h
  · rw [h];change 1%2^w ≤ _;exact (Nat.mod_le _ _).trans (by omega)
  · rw [h];exact (Nat.mod_le _ _).trans (by omega)
  · omega
  · omega
  · omega
private theorem addPointer {w H D : ℕ} {bs : List ℕ} {x y : BitVec w} (q : ℕ) (hq:q∈bs)
    (low:q ≤ x.toNat) (fit:x.toNat+y.toNat ≤ q+(D+(2*H+5)))
    (high:∀ z∈bs,z+(D+(2*H+5))<2^w) : Has bs H (D+(2*H+5)) .ptr (x+y):=by
  have noWrap:x.toNat+y.toNat <2^w:=lt_of_le_of_lt fit (high _ hq)
  refine ⟨q,hq,?_,?_⟩ <;> rw [BitVec.toNat_add,Nat.mod_eq_of_lt noWrap] <;>omega
private theorem plusSound {w H D : ℕ} {bs : List ℕ} {x y : BitVec w} {l r : Kind}
    (hx:Has bs H D l x) (hy:Has bs H D r y) (high:∀ q∈bs,q+(D+(2*H+5))<2^w):
    Has bs H (D+(2*H+5)) (plus l r) (x+y):=by
  unfold plus;split_ifs with rz lz baseOff ptrSmall offSmall smallSmall
  · subst r;change y=0 at hy;rw [hy,add_zero];exact loosen hx (by omega)
  · subst l;change x=0 at hx;rw [hx,zero_add];exact loosen hy (by omega)
  · obtain ⟨rfl,rfl⟩:=baseOff
    exact addPointer _ hx le_rfl (by change y.toNat ≤ D at hy;omega) high
  · obtain ⟨either,small⟩:=ptrSmall
    have bound:=boundedWord small hy
    rcases either with rfl | rfl
    · exact addPointer _ hx le_rfl (by omega) high
    · obtain ⟨q,hq,lo,hi⟩:=hx;exact addPointer q hq lo (by omega) high
  · obtain ⟨rfl,small⟩:=offSmall;have bound:=boundedWord small hy
    change x.toNat ≤ D at hx;change (x+y).toNat ≤ _;rw [BitVec.toNat_add];exact (Nat.mod_le _ _).trans (by omega)
  · obtain ⟨rfl,rfl⟩:=smallSmall;change x.toNat ≤ H at hx;change y.toNat ≤ H at hy
    change (x+y).toNat ≤ _;rw [BitVec.toNat_add];exact (Nat.mod_le _ _).trans (by omega)
  · trivial
private theorem smallDiff {w : ℕ} (a b : ℕ) (ha : a < 2^(w-1)) (hb : b < 2^(w-1)) :
    ((BitVec.ofNat w a)-(BitVec.ofNat w b)).msb = decide (a < b) := by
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
    by_cases h : a < b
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

private def selected {w : ℕ} (c : Config w) : Instr→Bool
  | .bltz r _=>(c.mem r).msb
  | _=>false
private def target {w : ℕ} (c : Config w) : Instr→Option ℕ
  | .store p _=>some (c.mem p).toNat
  | op=>writes op
private def value {w : ℕ} (c : Config w) : Instr→BitVec w
  | .one _=>1
  | .add _ i j=>c.mem i+c.mem j
  | .sub _ i j=>c.mem i-c.mem j
  | .udiv _ i j=>BitVec.udiv (c.mem i) (c.mem j)
  | .load _ p=>c.mem (c.mem p).toNat
  | .store _ r=>c.mem r
  | _=>0
private theorem upEq {w : ℕ} (f : ℕ→BitVec w) (i : ℕ) (v : BitVec w) (r : ℕ) :
    Function.update f i v r=if i=r then v else f r:=by
  by_cases eq:r=i
  · subst r;simp
  · simp [eq,Ne.symm eq]
private theorem execute {w : ℕ} {P : Program} {c : Config w} {op : Instr} (η : ℕ→BitVec w)
    (fetch:P[c.pc]?=some op) (valid:∀ r∈reads op,r<31) (noInput:c.input=[]) :
    let d:=step P η c;d.pc=nextPC c.pc (selected c op) op ∧ d.input=[] ∧
      ∀ r,d.mem r=if target c op=some r then value c op else c.mem r :=by
  cases op <;>simp [reads] at valid <;>
    simp [step,fetch,selected,nextPC,target,writes,value,Config.assign,upEq,noInput]
  split <;> simp_all
private theorem outputSound {w p H D : ℕ} {bs : List ℕ} {c : Config w} (op : Instr)
    (regs:∀ r,r<31 → Has bs H D (kind p r) (c.mem r)) (valid:∀ r∈reads op,r<31)
    (high:∀ q∈bs,q+(D+(2*H+5))<2^w) : Has bs H (D+(2*H+5)) (outputKind p op) (value c op):=by
  cases op <;>try trivial
  case add i j k=>exact plusSound (regs j (valid j (by simp [reads]))) (regs k (valid k (by simp [reads]))) high
  case sub i j k=>by_cases eq:j=k
                  · subst k;simp [outputKind,value,Has]
                  · simp [outputKind,Has,eq]
private structure Typed {w : ℕ} (bs : List ℕ) (H D : ℕ) (c : Config w) : Prop where
  within : c.pc<281
  noInput : c.input=[]
  registers (r : ℕ) (low:r<31) : Has bs H D (kind c.pc r) (c.mem r)
  comparison : c.pc=16 → c.mem 24=c.mem 20-c.mem 21
private theorem takenSmall {w H D : ℕ} {bs : List ℕ} {c : Config w} (st : Typed bs H D c)
    (pc:c.pc=16) (yes:(c.mem 24).msb=true) (short:2*H<2^(w-1)) : (c.mem 20).toNat ≤ H:=by
  have gr:=st.registers 20 (by decide);have hr:=st.registers 21 (by decide)
  rw [pc] at gr hr
  change (c.mem 20).toNat ≤ 2*H at gr;change (c.mem 21).toNat=H at hr
  have sign:=smallDiff (c.mem 20).toNat (c.mem 21).toNat (by omega : (c.mem 20).toNat<2^(w-1)) (by omega)
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at sign
  rw [st.comparison pc,sign] at yes
  have lt:=of_decide_eq_true yes;omega
set_option maxRecDepth 10000 in
private theorem typedStep {w H D : ℕ} {bs : List ℕ} {c : Config w} (η : ℕ→BitVec w) (st : Typed bs H D c)
    (low:∀q∈bs,31 ≤ q) (high:∀q∈bs,q+(D+(2*H+5))<2^w) (short:2*H<2^(w-1)) : Typed bs H (D+(2*H+5)) (step seededSnapshot η c):=by
  have length:seededSnapshot.length=281:=by decide
  have atPC:c.pc<seededSnapshot.length:=by rw [length];exact st.within
  let op:=seededSnapshot[c.pc]'atPC
  have fetch:seededSnapshot[c.pc]?=some op:=List.getElem?_eq_getElem atPC
  let take:=selected c op
  obtain ⟨after,cov,access,fixed,branch,gate⟩:=checked fetch take
  obtain ⟨dest,empty,mem⟩:=execute η fetch fixed st.noInput
  have mapLow (r : ℕ) (hr:r<31) : (target c op=some r) ↔ writes op=some r:=by
    cases eq:op with
    | store p v=>
      have typ:=st.registers p (fixed p (by simp [eq,reads]))
      rw [access p (by simp [eq,memPtr])] at typ
      obtain ⟨q,hq,lo,hi⟩:=typ
      have greater:=low q hq
      simp [target,writes,show (c.mem p).toNat≠r by omega]
    | _=>rfl
  refine ⟨dest▸after,empty,?_,?_⟩
  · intro r hr
    rw [dest];apply imply (cov ⟨r,hr⟩)
    rw [mem,if_congr (mapLow r hr) rfl rfl]
    unfold flow
    split_ifs with special changed changed
    · obtain ⟨pc,yes,rr⟩:=special;change r=20 at rr;subst r
      have opcode:=branch pc
      simp [opcode,writes] at changed
    · obtain ⟨pc,yes,rr⟩:=special;change r=20 at rr;subst r
      have opcode:=branch pc
      have b:(c.mem 24).msb=true:=by change selected c op=true at yes;simpa [opcode,selected] using yes
      exact takenSmall st pc b short
    · exact outputSound op st.registers fixed high
    · exact loosen (st.registers r hr) (by omega)
  · intro pc
    have atGate:nextPC c.pc take op=16:=dest.symm.trans pc
    obtain ⟨pre,opcode,_,_⟩:=gate atGate
    rw [mem,mem,mem,opcode]
    simp [target,writes,value]
private structure Geometry (w b : ℕ) (a : Layout) : Prop where
  total : 2*b=a.size
  size : 31 ≤ a.size
  lower (j : ℕ) (atBase : j∈[a.previous,a.result,a.frozen,a.active,a.scratch]) : 31 ≤ j
  upper (j : ℕ) (atBase : j∈[a.previous,a.result,a.frozen,a.active,a.scratch]) : j+a.size+4<2^(w-1)
  pr : scanApart a.previous a.size a.result a.size
  pf : scanApart a.previous a.size a.frozen a.size
  pa : scanApart a.previous a.size a.active a.size
  ps : scanApart a.previous a.size a.scratch a.size
  rf : scanApart a.result a.size a.frozen a.size
  ra : scanApart a.result a.size a.active a.size
  rs : scanApart a.result a.size a.scratch a.size
  fa : scanApart a.frozen a.size a.active a.size
  fs : scanApart a.frozen a.size a.scratch a.size
  as' : scanApart a.active a.size a.scratch a.size
private theorem geometry (w : ℕ) (swapped : Bool) (atLeast:11 ≤ w) : Geometry w (2^(w-6)) (physical w swapped) :=by
  let b:=2^(w-6)
  have split : 2*b=2^(w-5):=by rw [show w-5=(w-6)+1 by omega,pow_succ];exact Nat.mul_comm _ _
  have width : 2^(w-1)=16*(2^(w-5)):=by rw [show w-1=(w-5)+4 by omega,pow_add];norm_num;omega
  have large : 64 ≤ 2^(w-5):=Nat.pow_le_pow_right (by decide : 0<2) (show 6 ≤ w-5 by omega)
  cases swapped <;> constructor <;> simp only [physical,Bool.false_eq_true,if_false,if_true,scanApart] <;> intros
  all_goals try simp_all only [List.mem_cons,List.not_mem_nil,or_false]
  all_goals omega
private def bases (a : Layout) : List ℕ:=[a.previous,a.result,a.frozen,a.scratch]
private theorem geometryLower {w b : ℕ} {a : Layout} (g : Geometry w b a) (q : ℕ) (hq:q∈bases a) : 31 ≤ q:=by
  apply g.lower;simp [bases] at hq;simp;tauto
private theorem geometryUpper {w b : ℕ} {a : Layout} (g : Geometry w b a) (q : ℕ) (hq:q∈bases a) : q+a.size+4<2^(w-1):=by
  apply g.upper;simp [bases] at hq;simp;tauto
private theorem separate {w b : ℕ} {a : Layout} (g : Geometry w b a) (q : ℕ) (hq:q∈bases a):scanApart q a.size a.active a.size:=by
  simp [bases] at hq;rcases hq with rfl | rfl | rfl | rfl
  · exact g.pa
  · exact g.ra
  · exact g.fa
  · exact g.as'.symm
private theorem wordNat {w n : ℕ} (h:n<2^w) : (BitVec.ofNat w n).toNat=n:=by simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
private theorem typedSeed {w b : ℕ} {a : Layout} {c : Config w} {T : List ℕ} {edits : List Op}
    (g : Geometry w b a) (seed:Seed a c T edits) (H : ℕ) (hH:H=7*2^Nat.clog 2 edits.length)
    (fits:2*H+5<a.size) : Typed (bases a) H (2*H+5) c:=by
  obtain ⟨pc,input,r20,r21,r22,r23,r25,r26,r27,_,_,r30⟩:=seed
  have higher:2^(w-1) ≤ 2^w:=Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have high (q : ℕ) (hq:q∈bases a): q+a.size<2^w:=lt_of_lt_of_le (by have up:=geometryUpper g q hq;omega) higher
  have get {i q : ℕ} (h:c.mem i=BitVec.ofNat w q) (where':q∈bases a): (c.mem i).toNat∈bases a:=by
    rw [h,wordNat (by have up:=high q where';omega)];exact where'
  have fromF:=high a.frozen (by simp [bases])
  have expPos:1 ≤ 2^Nat.clog 2 edits.length:=Nat.one_le_pow _ _ (by decide)
  have sizeB:7*edits.length ≤ H:=by have small:=Nat.le_pow_clog (by decide : 1<2) edits.length;omega
  have g20:(c.mem 20).toNat ≤ 2*H:=by rw [r20,wordNat (by omega)];omega
  have g21:(c.mem 21).toNat=H:=by rw [r21,←hH,wordNat (by omega)]
  have f:=get r22 (by simp [bases]);have s:=get r23 (by simp [bases]);have p:=get r25 (by simp [bases]);have r:=get r26 (by simp [bases])
  have g27 : Has (bases a) H (2*H+5) .ptr (c.mem 27):=by
    refine ⟨a.frozen,by simp [bases],?_,?_⟩ <;> rw [r27,wordNat (by omega)] <;>omega
  refine ⟨by omega,input,?_,by omega⟩
  intro i hi;rw [pc];interval_cases i <;> trivial
private theorem safePointer {w b H D : ℕ} {c : Config w} {a : Layout} (g:Geometry w b a)
    (st:Typed (bases a) H D c) (fit:D<a.size) {op : Instr} (fetch:seededSnapshot[c.pc]?=some op)
    (q : ℕ) (readsHere:q∈(memPtr op).toList) : ¬inSpan a.active a.size (c.mem q).toNat:=by
  have checks:=checked fetch false
  have qr:q∈reads op:=by cases op <;>simp [memPtr] at readsHere <;>simp_all [reads]
  have h:=st.registers q (checks.2.2.2.1 q qr)
  rw [checks.2.2.1 q readsHere] at h
  obtain ⟨u,hu,lo,hi⟩:=h;have apart:=separate g u hu
  unfold inSpan scanApart at *;omega
private def overlay {w : ℕ} (a : Layout) (f : ℕ→BitVec w) (c : Config w) : Config w:=
  {c with mem:=fun i=>if inSpan a.active a.size i then f i else c.mem i}
private theorem overlayPut {w : ℕ} (a : Layout) (f : ℕ→BitVec w) (c : Config w) (i : ℕ) (v : BitVec w)
    (outside:¬inSpan a.active a.size i): (overlay a f c).assign i v=overlay a f (c.assign i v):=by
  unfold overlay Config.assign;congr 1;funext r;by_cases eq:r=i
  · subst r;simp [outside]
  · simp [eq]
private theorem overlayStep {w b H D : ℕ} {a : Layout} {c : Config w} (g : Geometry w b a) (st:Typed (bases a) H D c)
    (fit:D<a.size) (η : ℕ→BitVec w) (f : ℕ→BitVec w) :
    step seededSnapshot η (overlay a f c)=overlay a f (step seededSnapshot η c):=by
  have len:seededSnapshot.length=281:=by decide +kernel
  have pc:c.pc<seededSnapshot.length:=by rw [len];exact st.within
  let op:=seededSnapshot[c.pc]'pc
  have fetch:seededSnapshot[c.pc]?=some op:=List.getElem?_eq_getElem pc
  have low:31 ≤ a.active:=g.lower _ (by simp)
  have direct (r : ℕ) (hr:r∈reads op) : ¬inSpan a.active a.size r:=by
    have bound:=(checked fetch false).2.2.2.1 r hr;unfold inSpan;omega
  have indirect (r : ℕ) (hr:r∈(memPtr op).toList) := safePointer g st fit fetch r hr
  have same (r : ℕ) (h:¬inSpan a.active a.size r):(overlay a f c).mem r=c.mem r:=if_neg h
  have location:(overlay a f c).pc=c.pc:=rfl
  unfold step;rw [location,fetch]
  cases eq:op <;> simp only
  case one i=>exact overlayPut a f c i 1 (direct i (by simp [eq,reads]))
  case add i j k=>rw [same j (direct _ (by simp [eq,reads])),same k (direct _ (by simp [eq,reads]))];exact overlayPut _ _ _ _ _ (direct i (by simp [eq,reads]))
  case sub i j k=>rw [same j (direct _ (by simp [eq,reads])),same k (direct _ (by simp [eq,reads]))];exact overlayPut _ _ _ _ _ (direct i (by simp [eq,reads]))
  case udiv i j k=>rw [same j (direct _ (by simp [eq,reads])),same k (direct _ (by simp [eq,reads]))];exact overlayPut _ _ _ _ _ (direct i (by simp [eq,reads]))
  case load i p=>
    rw [same p (direct _ (by simp [eq,reads])),same _ (indirect p (by simp [eq,memPtr]))]
    exact overlayPut _ _ _ _ _ (direct i (by simp [eq,reads]))
  case store p r=>
    rw [same p (direct _ (by simp [eq,reads])),same r (direct _ (by simp [eq,reads]))]
    exact overlayPut _ _ _ _ _ (indirect p (by simp [eq,memPtr]))
  case bltz i dst=>rw [same i (direct _ (by simp [eq,reads]))];split <;>rfl
  case jmp=>rfl
  case read i=>simp [overlay,st.noInput]
  all_goals exact (Nat.lt_irrefl 31 ((checked fetch false).2.2.2.1 31 (by simp [eq,reads]))).elim
private theorem runSucc {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (n : ℕ) : run P η c (n+1)=step P η (run P η c n):=by
  unfold run;rw [Function.iterate_succ_apply']
private theorem overlaySelf {w : ℕ} (a : Layout) (c : Config w) : overlay a c.mem c=c:=by simp [overlay]

theorem solution (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w) (swapped : Bool)
    (old now : ℕ) (T : List ℕ) (edits : List Op) (current:2 ≤ now) (oldFits:old ≤ maxLen k σ)
    (nowFits:now ≤ maxLen k σ) (arrivals:edits.length ≤ phaseLength old) (η : ℕ→BitVec w) (c : Config w) :
    let a:=physical w swapped;let deadline:=((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now))
    let patch:=fun (d : Config w) (f : ℕ→BitVec w)=>{d with mem:=fun i=>if inSpan a.active a.size i then f i else d.mem i}
    Seed a c T edits →
    (∀ j n,j+n ≤ deadline → ∀ f : ℕ→BitVec w,
      run seededSnapshot η (patch (run seededSnapshot η c j) f) n=patch (run seededSnapshot η c (j+n)) f) ∧
    ∀ j ≤ deadline,∀ i,inSpan a.active a.size i → (run seededSnapshot η c j).mem i=c.mem i :=by
  intro a deadline patch seed
  let H:=7*2^Nat.clog 2 edits.length;let B:=2*H+5;let b:=2^(w-6)
  have bigw:11 ≤ w:=by
    let u:=widthReq k σ;change 12*u ≤ w at wide
    have bound:maxLen k σ+maxWord σ+3 ≤ 2^u:=Nat.le_pow_clog (by decide : 1<2) _
    have u2:2 ≤ u:=by by_contra nf;interval_cases u <;>norm_num at bound <;>omega
    omega
  have g : Geometry w b a:=geometry w swapped bigw
  have split:=g.total
  have gap:(deadline+2)*B<a.size:=by cases swapped <;>exact slackBudget k w σ wide old now edits.length deadline current oldFits nowFits arrivals le_rfl
  have first:B<a.size:=by
    have bound:1*B ≤ (deadline+2)*B:=Nat.mul_le_mul_right _ (by omega)
    simpa using lt_of_le_of_lt bound gap
  have boot:=typedSeed g seed H rfl first
  have pLow:=geometryLower g;have pHigh:=geometryUpper g
  have highWord:2^(w-1) ≤ 2^w:=Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have wordBound:=pHigh a.previous (by simp [bases])
  have sbound:2*H<2^(w-1):=by dsimp only [B] at first;omega
  have allTyped (t : ℕ) (ht:t ≤ deadline) : Typed (bases a) H ((t+1)*B) (run seededSnapshot η c t):=by
    induction t with
    | zero=>simpa [run,B] using boot
    | succ t ih=>
      have nextBound:(t+1)*B+(2*H+5)<a.size:=by
        have less: (t+2)*B ≤ (deadline+2)*B:=Nat.mul_le_mul_right _ (by omega)
        rw [show t+2=(t+1)+1 by omega,Nat.succ_mul] at less
        change (t+1)*B+B<a.size;omega
      have next:=typedStep η (ih (by omega)) pLow (fun q hq=>by have up:=pHigh q hq;omega) sbound
      rw [runSucc,Nat.succ_mul];exact next
  have updates (j n : ℕ) (t:j+n ≤ deadline) (f : ℕ→BitVec w) :
      run seededSnapshot η (overlay a f (run seededSnapshot η c j)) n=overlay a f (run seededSnapshot η c (j+n)):=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [runSucc,ih (by omega),←Nat.add_assoc,runSucc]
      apply overlayStep g (allTyped (j+n) (by omega)) _ η f
      have scale:((j+n)+1)*B ≤ (deadline+2)*B:=Nat.mul_le_mul_right _ (by omega)
      omega
  refine ⟨updates,?_⟩
  intro j hj i inside
  have equality:=updates 0 j (by omega) c.mem
  change run seededSnapshot η (overlay a c.mem c) j=overlay a c.mem (run seededSnapshot η c (0+j)) at equality
  rw [overlaySelf,Nat.zero_add] at equality
  simpa only [overlay,if_pos inside] using congrArg (fun (d:Config w)=>d.mem i) equality
