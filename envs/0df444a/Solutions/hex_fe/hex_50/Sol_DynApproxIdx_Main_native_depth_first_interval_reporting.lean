-- Prove2me | solution 1 for DynApproxIdx.Main.native_depth_first_interval_reporting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T11:53:06.860331+00:00
-- url     : https://prove2.me/submissions/394199b9-06da-45f5-8d29-51e38f97942d

import Definitions.hex_1c.hex_5a.Def_DynApproxIdx_Main_NativeIntervalTraversal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeIntervalTraversal DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : V R s (.lit x) x := ⟨bound,rfl⟩
private theorem regV {R : ℕ} (s : NatState) (r x : ℕ) (lo : r<64) (bound : x<R) (eq : s.mem r=x) : V R s (reg r) x := ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem plusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.add l.2 r.2⟩
private theorem loadV {R j x : ℕ} {s : NatState} {e : Expr} (addr : V R s e j) (high : 128 ≤ j) (bound : x<R) (eq : s.mem j=x) : V R s (.load e) x := by
  have v : s.mem (e.eval s.mem)=x := addr.2 ▸ eq
  exact ⟨⟨addr.1,Or.inr (addr.2 ▸ high),v.trans_lt bound⟩,v⟩
private theorem setV {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by obtain ⟨fit,rfl⟩:=v;exact .set fit
private theorem storeV {R x j : ℕ} {s : NatState} {a e : Expr} (addr : V R s a j) (high : 128 ≤ j) (v : V R s e x) :
    BEval R (.store a e) s 1 (s.put j x) := by
  have ev : BEval R (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem)) := .store addr.1 (Or.inr (addr.2 ▸ high)) v.1
  rwa [addr.2,v.2] at ev

private theorem minusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a-b) (x-y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.sub l.2 r.2⟩
private theorem divV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a/b) (x/y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.div l.2 r.2⟩
private theorem ptrV {R p : ℕ} {s : NatState} (large : 160 ≤ p) (bound : p<R) (eq : s.mem topCell=p) : V R s ptr p :=
  loadV (litV s topCell (by change 156<R;omega)) (by decide) bound eq
private theorem baseV {R p : ℕ} {s : NatState} (large : 160 ≤ p) (bound : p<R) (eq : s.mem baseCell=p) : V R s (ctrl baseCell) p :=
  loadV (litV s baseCell (by change 155<R;omega)) (by decide) bound eq
private theorem tailV {R p x n : ℕ} {s : NatState} (lo : 160 ≤ p) (fit : p+3<R) (eq : s.mem topCell=p+3) (off : n ≤ 3) (xfit : x<R)
    (val : s.mem (p+(3-n))=x) : V R s (fromTop n) x := by
  have ptr:=ptrV (by omega : 160 ≤ p+3) fit eq
  have valP:=minusV ptr (litV _ n (by omega))
  have sub : p+3-n=p+(3-n) := by omega
  rw [←sub] at val
  exact loadV valP (by omega) xfit val
private theorem stackCopy (base : ℕ) (xs : List Job) {s d : ℕ→ℕ} (rep : stackAt base s xs)
    (agree : ∀z,base ≤ z → z < base+3*xs.length → d z=s z) : stackAt base d xs := by
  induction xs with
  | nil=>trivial
  | cons j xs ih=>
    obtain ⟨head,tail⟩:=rep
    have H:=List.length_cons (a:=j) (as:=xs)
    refine ⟨⟨(agree _ (by omega) (by omega)).trans head.1,(agree _ (by omega) (by omega)).trans head.2.1,(agree _ (by omega) (by omega)).trans head.2.2⟩,
      ih tail (fun z l u=>agree z l (by omega))⟩
private theorem stateCopy {base : ℕ} {xs : List Job} {s d : NatState} (st : state base xs s) (slots : ℕ) (length : xs.length ≤ slots)
    (same : ∀ a,a=baseCell ∨ a=topCell ∨ (base ≤ a ∧ a<base+3*slots) → d.mem a=s.mem a) : state base xs d :=
  ⟨(same _ (.inl rfl)).trans st.1,(same _ (.inr (.inl rfl))).trans st.2.1,
     stackCopy base xs st.2.2 (fun z lo hi=>same z (.inr (.inr ⟨lo,by omega⟩)))⟩
private def localFrame (b n : ℕ) (s d : NatState) := ∀z,¬area b n z → d.mem z=s.mem z
private def safeJob (R bound : ℕ) (j : Job) := j.fuel<R ∧ 0<j.width ∧ j.lo+j.width ≤ bound
private def ready (R base slots bound : ℕ) (job : Job) (tail : List Job) (s : NatState) := 160 ≤ base ∧ base+3*slots<R ∧
  bound<R ∧ tail.length+1 ≤ slots ∧ safeJob R bound job ∧ state base (job::tail) s
private theorem rowValues {R base slots bound : ℕ} {j : Job} {xs : List Job} {s : NatState} (h : ready R base slots bound j xs s) :
    V R s fuel j.fuel ∧ V R s lower j.lo ∧ V R s width j.width := by
  obtain ⟨bl,cap,bb,len,⟨jfit,nonempty,jhi⟩,_,top,row,tail⟩:=h
  let p:=base+3*xs.length
  have e : s.mem topCell=p+3 := by simp only [List.length_cons] at top;dsimp [p];omega
  have big : 160 ≤ p := by dsimp [p];omega
  have fit : p+3<R := by dsimp [p];omega
  exact ⟨tailV big fit e (by decide) jfit (by simpa using row.1),tailV big fit e (by decide) (by omega) row.2.1,
    tailV big fit e (by decide) (by omega) row.2.2⟩
private theorem argsRun {R base slots bound : ℕ} {j : Job} {xs : List Job} {s : NatState} (h : ready R base slots bound j xs s) :
    ∃ d,BEval R testArgs s 2 d ∧ d.mem 50=j.lo ∧ d.mem 51=j.lo+(j.width-1) ∧ ready R base slots bound j xs d ∧
      d.input=s.input ∧ d.output=s.output ∧ localFrame base slots s d := by
  let u:=s.put 50 j.lo
  let d:=u.put 51 (j.lo+(j.width-1))
  have share (a : ℕ) (hi : 128 ≤ a) : u.mem a=s.mem a := keep _ _ _ _ (by omega)
  have old := rowValues h
  have made {v : NatState} (same : ∀z,128 ≤ z → v.mem z=s.mem z) : ready R base slots bound j xs v := by
    obtain ⟨bl,cap,bnd,len,safe,st⟩:=h
    exact ⟨bl,cap,bnd,len,safe,stateCopy st slots (by simpa) (fun z hz=>same z (by rcases hz with rfl|rfl|range <;>first | decide | omega))⟩
  have inU:=rowValues (made share)
  have fit : 1<R := by obtain ⟨_,_,_,_,_,_⟩:=h;omega
  have last:=plusV inU.2.1 (minusV inU.2.2 (litV _ 1 fit))
  refine ⟨d,.seq (setV old.2.1) (setV last),by simp [d,u,NatState.put],by simp [d,NatState.put],
    made (fun z hi=>(keep _ _ _ _ (by omega)).trans (share _ hi)),rfl,rfl,?_⟩
  intro z no
  have ne (r : ℕ) (reg : r∈regs) : z≠r := fun eq=>no (Or.inl (eq ▸ reg))
  exact (keep _ _ _ _ (ne 51 (by decide))).trans (keep _ _ _ _ (ne 50 (by decide)))
private theorem popRun {R base slots bound : ℕ} {j : Job} {xs : List Job} {s : NatState} (h : ready R base slots bound j xs s) :
    ∃ d,BEval R pop s 1 d ∧ state base xs d ∧ d.input=s.input ∧ d.output=s.output ∧ localFrame base slots s d := by
  obtain ⟨bl,cap,bb,len,safe,baseE,top,row,rest⟩:=h
  let end_:=base+3*xs.length
  have tp : s.mem topCell=end_+3 := by simp only [List.length_cons] at top;dsimp [end_];omega
  have big : 160 ≤ end_ := by dsimp [end_];omega
  have fit : end_+3<R := by dsimp [end_];omega
  have result:=minusV (ptrV (by omega : 160 ≤ end_+3) fit tp) (litV _ 3 (by omega))
  rw [Nat.add_sub_cancel] at result
  let d:=s.put topCell end_
  refine ⟨d,storeV (litV _ _ (by change 156<R;omega)) (by decide) result,⟨(keep _ _ _ _ (by decide)).trans baseE,by simp [d,NatState.put,end_],
    stackCopy base xs rest (fun z hi _=>keep _ _ _ _ (by change z≠156;omega))⟩,rfl,rfl,?_⟩
  intro z no;exact keep _ _ _ _ (fun eq=>no (.inr (.inl eq)))

private theorem splitRun {R base slots bound : ℕ} {j : Job} {xs : List Job} {s : NatState} (h : ready R base slots bound j xs s)
    (room : xs.length+2 ≤ slots) :
    ∃ d,BEval R push s 11 d ∧ state base (j.left::j.right::xs) d ∧ d.input=s.input ∧ d.output=s.output ∧ localFrame base slots s d := by
  obtain ⟨floor,space,bmax,jobs,⟨fuelFit,widthPos,upper⟩,baseE,top,row,rest⟩:=h
  let p:=base+3*xs.length
  have large : 160 ≤ p := by dsimp [p];omega
  have cap : p+6<R := by dsimp [p];omega
  have topS : s.mem topCell=p+3 := by simp only [List.length_cons] at top;dsimp [p];omega
  have fuelS : s.mem p=j.fuel := row.1
  have lowS : s.mem (p+1)=j.lo := row.2.1
  have widthS : s.mem (p+2)=j.width := row.2.2
  have old {v : NatState} (same : ∀z,128 ≤ z → v.mem z=s.mem z) :
      V R v fuel j.fuel ∧ V R v lower j.lo ∧ V R v width j.width := by
    have top_ : v.mem topCell=p+3 := (same _ (by decide)).trans topS
    exact ⟨tailV large (by omega) top_ (by decide) fuelFit (by simpa using (same _ (by omega)).trans fuelS),
      tailV large (by omega) top_ (by decide) (by omega) ((same _ (by omega)).trans lowS),
      tailV large (by omega) top_ (by decide) (by omega) ((same _ (by omega)).trans widthS)⟩
  have U0 (z : ℕ) (_ : 128 ≤ z) : s.mem z=s.mem z := rfl
  let y1:=s.put 57 (j.fuel-1)
  have E1 : V R s (fuel-1) (j.fuel-1) := minusV (old U0).1 (litV _ 1 (by omega))
  have M1 : BEval R (.set 57 (fuel-1)) s 1 y1 := setV E1
  have U1 (z : ℕ) (hz : 128 ≤ z) : y1.mem z=s.mem z := (keep _ _ _ _ (by omega)).trans (U0 _ hz)
  let y2:=y1.put 58 (j.lo)
  have E2 : V R y1 (lower) (j.lo) := (old U1).2.1
  have M2 : BEval R (.set 58 (lower)) y1 1 y2 := setV E2
  have U2 (z : ℕ) (hz : 128 ≤ z) : y2.mem z=s.mem z := (keep _ _ _ _ (by omega)).trans (U1 _ hz)
  let y3:=y2.put 59 (j.width/2)
  have E3 : V R y2 (width/2) (j.width/2) := divV (old U2).2.2 (litV _ 2 (by omega))
  have M3 : BEval R (.set 59 (width/2)) y2 1 y3 := setV E3
  have U3 (z : ℕ) (hz : 128 ≤ z) : y3.mem z=s.mem z := (keep _ _ _ _ (by omega)).trans (U2 _ hz)
  let y4:=y3.put 60 (j.width)
  have E4 : V R y3 (width) (j.width) := (old U3).2.2
  have M4 : BEval R (.set 60 (width)) y3 1 y4 := setV E4
  have U4 (z : ℕ) (hz : 128 ≤ z) : y4.mem z=s.mem z := (keep _ _ _ _ (by omega)).trans (U3 _ hz)

  have r57 : y4.mem 57=j.fuel-1 := by simp [y4,y3,y2,y1,NatState.put]
  have r58 : y4.mem 58=j.lo := by simp [y4,y3,y2,NatState.put]
  have r59 : y4.mem 59=j.width/2 := by simp [y4,y3,NatState.put]
  have r60 : y4.mem 60=j.width := by simp [y4,NatState.put]
  have P4 : y4.mem topCell=p+3 := (U4 _ (by decide)).trans topS
  have L4 (z : ℕ) (_ : z<64) : y4.mem z=y4.mem z := rfl
  let y5:=y4.put (p) (j.fuel-1)
  have A5 : V R y4 (ptr-3) (p) := by
    have e:=minusV (ptrV (by omega : 160 ≤ p+3) (by omega : p+3<R) P4) (litV _ 3 (by omega));exact ⟨e.1,e.2.trans (by omega)⟩
  have E5 : V R y4 (reg 57) (j.fuel-1) := (regV _ 57 _ (by decide) (by omega) ((L4 _ (by decide)).trans r57))
  have M5 : BEval R (.store (ptr-3) (reg 57)) y4 1 y5 := storeV A5 (by omega) E5
  have P5 : y5.mem topCell=p+3 := (keep _ _ _ _ (by change 156≠_;omega)).trans P4
  have L5 (z : ℕ) (hz : z<64) : y5.mem z=y4.mem z := (keep _ _ _ _ (by omega)).trans (L4 _ hz)
  let y6:=y5.put (p+1) (j.lo+j.width/2)
  have A6 : V R y5 (ptr-2) (p+1) := by
    have e:=minusV (ptrV (by omega : 160 ≤ p+3) (by omega : p+3<R) P5) (litV _ 2 (by omega));exact ⟨e.1,e.2.trans (by omega)⟩
  have E6 : V R y5 (reg 58+reg 59) (j.lo+j.width/2) := plusV (regV _ 58 _ (by decide) (by omega) ((L5 _ (by decide)).trans r58)) (regV _ 59 _ (by decide) (by omega) ((L5 _ (by decide)).trans r59))
  have M6 : BEval R (.store (ptr-2) (reg 58+reg 59)) y5 1 y6 := storeV A6 (by omega) E6
  have P6 : y6.mem topCell=p+3 := (keep _ _ _ _ (by change 156≠_;omega)).trans P5
  have L6 (z : ℕ) (hz : z<64) : y6.mem z=y4.mem z := (keep _ _ _ _ (by omega)).trans (L5 _ hz)
  let y7:=y6.put (p+2) (j.width-j.width/2)
  have A7 : V R y6 (ptr-1) (p+2) := by
    have e:=minusV (ptrV (by omega : 160 ≤ p+3) (by omega : p+3<R) P6) (litV _ 1 (by omega));exact ⟨e.1,e.2.trans (by omega)⟩
  have E7 : V R y6 (reg 60-reg 59) (j.width-j.width/2) := minusV (regV _ 60 _ (by decide) (by omega) ((L6 _ (by decide)).trans r60)) (regV _ 59 _ (by decide) (by omega) ((L6 _ (by decide)).trans r59))
  have M7 : BEval R (.store (ptr-1) (reg 60-reg 59)) y6 1 y7 := storeV A7 (by omega) E7
  have P7 : y7.mem topCell=p+3 := (keep _ _ _ _ (by change 156≠_;omega)).trans P6
  have L7 (z : ℕ) (hz : z<64) : y7.mem z=y4.mem z := (keep _ _ _ _ (by omega)).trans (L6 _ hz)
  let y8:=y7.put (p+3) (j.fuel-1)
  have A8 : V R y7 (ptr) (p+3) := (ptrV (by omega : 160 ≤ p+3) (by omega : p+3<R) P7)
  have E8 : V R y7 (reg 57) (j.fuel-1) := (regV _ 57 _ (by decide) (by omega) ((L7 _ (by decide)).trans r57))
  have M8 : BEval R (.store (ptr) (reg 57)) y7 1 y8 := storeV A8 (by omega) E8
  have P8 : y8.mem topCell=p+3 := (keep _ _ _ _ (by change 156≠_;omega)).trans P7
  have L8 (z : ℕ) (hz : z<64) : y8.mem z=y4.mem z := (keep _ _ _ _ (by omega)).trans (L7 _ hz)
  let y9:=y8.put (p+4) (j.lo)
  have A9 : V R y8 (ptr+1) (p+4) := by
    have e:=plusV (ptrV (by omega : 160 ≤ p+3) (by omega : p+3<R) P8) (litV _ 1 (by omega));exact ⟨e.1,e.2.trans (by omega)⟩
  have E9 : V R y8 (reg 58) (j.lo) := (regV _ 58 _ (by decide) (by omega) ((L8 _ (by decide)).trans r58))
  have M9 : BEval R (.store (ptr+1) (reg 58)) y8 1 y9 := storeV A9 (by omega) E9
  have P9 : y9.mem topCell=p+3 := (keep _ _ _ _ (by change 156≠_;omega)).trans P8
  have L9 (z : ℕ) (hz : z<64) : y9.mem z=y4.mem z := (keep _ _ _ _ (by omega)).trans (L8 _ hz)
  let y10:=y9.put (p+5) (j.width/2)
  have A10 : V R y9 (ptr+2) (p+5) := by
    have e:=plusV (ptrV (by omega : 160 ≤ p+3) (by omega : p+3<R) P9) (litV _ 2 (by omega));exact ⟨e.1,e.2.trans (by omega)⟩
  have E10 : V R y9 (reg 59) (j.width/2) := (regV _ 59 _ (by decide) (by omega) ((L9 _ (by decide)).trans r59))
  have M10 : BEval R (.store (ptr+2) (reg 59)) y9 1 y10 := storeV A10 (by omega) E10
  have P10 : y10.mem topCell=p+3 := (keep _ _ _ _ (by change 156≠_;omega)).trans P9
  have L10 (z : ℕ) (hz : z<64) : y10.mem z=y4.mem z := (keep _ _ _ _ (by omega)).trans (L9 _ hz)
  let y11:=y10.put (topCell) (p+6)
  have A11 : V R y10 (.lit topCell) (topCell) := litV _ topCell (by change 156<R;omega)
  have E11 : V R y10 (ptr+3) (p+6) := by
    have e:=plusV (ptrV (by omega : 160 ≤ p+3) (by omega : p+3<R) P10) (litV _ 3 (by omega));exact ⟨e.1,e.2.trans (by omega)⟩
  have M11 : BEval R (.store (.lit topCell) (ptr+3)) y10 1 y11 := storeV A11 (by decide) E11
  have ev : BEval R push s 11 y11 := .seq M1 (.seq M2 (.seq M3 (.seq M4 (.seq M5 (.seq M6 (.seq M7 (.seq M8 (.seq M9 (.seq M10 (.seq M11 (.skip _)))))))))))

  have unmodified (z : ℕ) (low : z≠57 ∧ z≠58 ∧ z≠59 ∧ z≠60) (ctrl : z≠topCell) (away : z<p ∨ p+6 ≤ z) : y11.mem z=s.mem z := by
    dsimp only [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1]
    simp only [keep _ _ _ _ ctrl,keep _ _ _ _ (show z≠p+5 by omega),keep _ _ _ _ (show z≠p+4 by omega),
      keep _ _ _ _ (show z≠p+3 by omega),keep _ _ _ _ (show z≠p+2 by omega),keep _ _ _ _ (show z≠p+1 by omega),keep _ _ _ _ (show z≠p by omega),
      keep _ _ _ _ low.2.2.2,keep _ _ _ _ low.2.2.1,keep _ _ _ _ low.2.1,keep _ _ _ _ low.1]
  have newTop : y11.mem topCell=p+6 := by simp [y11,NatState.put]
  have value5 : y11.mem (p)=j.fuel-1 := by
    apply (keep y10 (topCell) (p+6) (p) (by change _≠156;omega)).trans
    apply (keep y9 (p+5) (j.width/2) (p) (by omega)).trans
    apply (keep y8 (p+4) (j.lo) (p) (by omega)).trans
    apply (keep y7 (p+3) (j.fuel-1) (p) (by omega)).trans
    apply (keep y6 (p+2) (j.width-j.width/2) (p) (by omega)).trans
    apply (keep y5 (p+1) (j.lo+j.width/2) (p) (by omega)).trans
    simp [y5,NatState.put]
  have value6 : y11.mem (p+1)=j.lo+j.width/2 := by
    apply (keep y10 (topCell) (p+6) (p+1) (by change _≠156;omega)).trans
    apply (keep y9 (p+5) (j.width/2) (p+1) (by omega)).trans
    apply (keep y8 (p+4) (j.lo) (p+1) (by omega)).trans
    apply (keep y7 (p+3) (j.fuel-1) (p+1) (by omega)).trans
    apply (keep y6 (p+2) (j.width-j.width/2) (p+1) (by omega)).trans
    simp [y6,NatState.put]
  have value7 : y11.mem (p+2)=j.width-j.width/2 := by
    apply (keep y10 (topCell) (p+6) (p+2) (by change _≠156;omega)).trans
    apply (keep y9 (p+5) (j.width/2) (p+2) (by omega)).trans
    apply (keep y8 (p+4) (j.lo) (p+2) (by omega)).trans
    apply (keep y7 (p+3) (j.fuel-1) (p+2) (by omega)).trans
    simp [y7,NatState.put]
  have value8 : y11.mem (p+3)=j.fuel-1 := by
    apply (keep y10 (topCell) (p+6) (p+3) (by change _≠156;omega)).trans
    apply (keep y9 (p+5) (j.width/2) (p+3) (by omega)).trans
    apply (keep y8 (p+4) (j.lo) (p+3) (by omega)).trans
    simp [y8,NatState.put]
  have value9 : y11.mem (p+4)=j.lo := by
    apply (keep y10 (topCell) (p+6) (p+4) (by change _≠156;omega)).trans
    apply (keep y9 (p+5) (j.width/2) (p+4) (by omega)).trans
    simp [y9,NatState.put]
  have value10 : y11.mem (p+5)=j.width/2 := by
    apply (keep y10 (topCell) (p+6) (p+5) (by change _≠156;omega)).trans
    simp [y10,NatState.put]
  have right : j.right.stored p y11.mem := ⟨value5,value6,value7⟩
  have left : j.left.stored (p+3) y11.mem := ⟨value8,value9,value10⟩
  have initial : stackAt base y11.mem xs := stackCopy base xs rest (fun z hz up=>unmodified _ (by omega) (by change z≠156;omega) (.inl up))
  refine ⟨y11,ev,⟨(unmodified _ (by decide) (by decide) (.inl (by change 155<p;omega))).trans baseE,?_,?_,right,initial⟩,rfl,rfl,?_⟩
  · rw [newTop];simp only [p,List.length_cons];omega
  · simpa only [p,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using left
  · intro z no
    have reg (a : ℕ) (in_ : a∈regs) : z≠a := fun eq=>no (Or.inl (eq ▸ in_))
    have noRegion : ¬(base ≤ z ∧ z < base+3*slots) := fun h=>no (.inr (.inr h))
    exact unmodified _ ⟨reg 57 (by decide),reg 58 (by decide),reg 59 (by decide),reg 60 (by decide)⟩
      (fun e=>no (.inr (.inl e))) (by dsimp [p];omega)
private theorem leafRun {R base slots bound : ℕ} {j : Job} {xs : List Job} {s : NatState} (h : ready R base slots bound j xs s) :
    ∃ d,BEval R leaf s 2 d ∧ state base xs d ∧ d.input=s.input ∧ d.output=s.output++[j.lo] ∧ localFrame base slots s d := by
  let u:NatState:={s with output:=s.output++[j.lo]}
  have v:=(rowValues h).2.1
  have wrote : BEval R (.write lower) s 1 u := by have w : BEval R (.write lower) s 1 {s with output:=s.output++[lower.eval s.mem]} := .write v.1;simpa only [v.2] using w
  have next : ready R base slots bound j xs u := h
  obtain ⟨d,a,b,c,e,f⟩:=popRun next
  exact ⟨d,.seq wrote a,b,c,e,f⟩
private def kids (answer : Bool) (j : Job) : List Job := if answer && decide (0<j.fuel ∧ 1<j.width) then [j.left,j.right] else []
private def hits (answer : Bool) (j : Job) : List ℕ := if answer && decide (j.fuel=0 ∨ j.width ≤ 1) then [j.lo] else []
private theorem dispatch (R base slots bound : ℕ) (j : Job) (xs : List Job) (s : NatState) (answer : Bool) (h : ready R base slots bound j xs s)
    (room : xs.length+j.fuel+1 ≤ slots) (result : s.mem 22=(if answer then 1 else 0)) :
    ∃ k d,k ≤ 14 ∧ BEval R (.ifLt 0 (reg 22) positive pop) s k d ∧ state base (kids answer j++xs) d ∧
      d.input=s.input ∧ d.output=s.output++hits answer j ∧ localFrame base slots s d := by
  have big : 1<R := by obtain ⟨_,_,_,_,_,_⟩:=h;omega
  have f:=(rowValues h).1;have w:=(rowValues h).2.2
  have test : (0:Expr).small R s.mem ∧ (reg 22).small R s.mem := ⟨by change 0<R;omega,(regV _ _ _ (by decide) (by split <;>omega) result).1⟩
  have cf : (0:Expr).small R s.mem ∧ fuel.small R s.mem := ⟨test.1,f.1⟩
  have cw : (1:Expr).small R s.mem ∧ width.small R s.mem := ⟨by change 1<R;omega,w.1⟩
  cases answer with
  | false=>
    obtain ⟨d,act,st,di,doo,fr⟩:=popRun h
    exact ⟨_,d,by decide,.no test (by change s.mem 22 ≤ 0;simpa using result.le) act,by simpa [kids] using st,di,by simpa [hits] using doo,fr⟩
  | true=>
    have yes : (0:Expr).eval s.mem<(reg 22).eval s.mem := by change 0<s.mem 22;rw [result];decide
    by_cases nonzero : 0<j.fuel
    · have fYes : (0:Expr).eval s.mem<fuel.eval s.mem := by rw [f.2];exact nonzero
      by_cases multiple : 1<j.width
      · obtain ⟨d,act,st,di,doo,fr⟩:=splitRun h (by omega)
        exact ⟨_,d,by decide,.yes test yes (.yes cf fYes (.yes cw (by rw [w.2];exact multiple) act)),
          by simpa [kids,nonzero,multiple] using st,di,by simpa [hits,show j.fuel≠0 by omega,show ¬j.width≤1 by omega] using doo,fr⟩
      · obtain ⟨d,act,st,di,doo,fr⟩:=leafRun h
        exact ⟨_,d,by decide,.yes test yes (.yes cf fYes (.no cw (by rw [w.2];exact Nat.le_of_not_gt multiple) act)),
          by simpa [kids,multiple] using st,di,by simpa [hits,show j.width≤1 by omega] using doo,fr⟩
    · obtain ⟨d,act,st,di,doo,fr⟩:=leafRun h
      exact ⟨_,d,by decide,.yes test yes (.no cf (by rw [f.2];exact Nat.le_of_not_gt nonzero) act),
        by simpa [kids,nonzero] using st,di,by simpa [hits,show j.fuel=0 by omega] using doo,fr⟩

private theorem nodeRun {R base slots bound budget : ℕ} {code : Cmd} {test : ℕ→ℕ→Bool} {I : NatState→Prop} {protect : ℕ→Prop}
    (stable : Supported I base slots) (disjoint : ∀z,protect z → ¬area base slots z)
    (oracle : Oracle R base slots bound budget code test I protect) (j : Job) (xs : List Job) (s : NatState)
    (h : ready R base slots bound j xs s) (room : xs.length+j.fuel+1 ≤ slots) (inv : I s) :
    let b:=test j.lo (j.lo+(j.width-1))
    ∃ k d,k ≤ budget+16 ∧ BEval R (node code) s k d ∧ state base (kids b j++xs) d ∧
      d.input=s.input ∧ d.output=s.output++hits b j ∧ I d ∧ frame protect s d := by
  intro b
  obtain ⟨u,prep,lo,hi,rdy,ui,uo,frU⟩:=argsRun h
  have uInv:=stable s u inv frU
  obtain ⟨_,_,_,len,⟨_,pos,size⟩,st⟩:=rdy
  obtain ⟨k,v,small,runTest,answer,vInv,vi,vo,frV,preserve⟩:=oracle u j.lo (j.lo+(j.width-1)) uInv lo hi (by omega) (by omega)
  have again : ready R base slots bound j xs v := ⟨h.1,h.2.1,h.2.2.1,len,h.2.2.2.2.1,stateCopy st slots (by simpa) preserve⟩
  obtain ⟨n,d,tm,act,st',di,doo,frD⟩:=dispatch R base slots bound j xs v b again room answer
  exact ⟨_,d,by omega,.seq prep (.seq runTest act),st',di.trans (vi.trans ui),
    by rw [doo,vo,uo],stable v d vInv frD,fun z hz=>(frD z (disjoint z hz)).trans ((frV z hz).trans (frU z (disjoint z hz)))⟩

private inductive WalkPrefix (R : ℕ) (code : Cmd) : NatState→ℕ→NatState→Prop where
  | nil (s) : WalkPrefix R code s 0 s
  | more {s t d n k} (guard : (ctrl baseCell).small R s.mem ∧ ptr.small R s.mem)
      (yes : (ctrl baseCell).eval s.mem<ptr.eval s.mem) (act : BEval R (node code) s n t)
      (tail : WalkPrefix R code t k d) : WalkPrefix R code s (1+n+k) d
private theorem appendWalk {R code s t d n k} (left : WalkPrefix R code s n t) (right : WalkPrefix R code t k d) :
    WalkPrefix R code s (n+k) d := by
  induction left with
  | nil=>simpa using right
  | more guard yes act tail ih=>simpa only [Nat.add_assoc] using WalkPrefix.more guard yes act (ih right)
private theorem finishWalk {R code s d n} (left : WalkPrefix R code s n d) (guard : (ctrl baseCell).small R d.mem ∧ ptr.small R d.mem)
    (no : ptr.eval d.mem ≤ (ctrl baseCell).eval d.mem) : BEval R (walk code) s (n+1) d := by
  induction left with
  | nil=>exact .stop guard no
  | more g y a t ih=>simpa only [Nat.add_assoc] using (show BEval R (walk code) _ _ _ from .more g y a (ih guard no))
private theorem visit {R base slots bound budget : ℕ} {code : Cmd} {test : ℕ→ℕ→Bool} {I : NatState→Prop} {protect : ℕ→Prop}
    (stable : Supported I base slots) (disjoint : ∀z,protect z → ¬area base slots z)
    (oracle : Oracle R base slots bound budget code test I protect) (fuel lo wid : ℕ) (xs : List Job) (s : NatState)
    (h : ready R base slots bound ⟨fuel,lo,wid⟩ xs s) (room : xs.length+fuel+1 ≤ slots) (inv : I s) :
    let ans:=ReportingIntervals.bisect test fuel lo wid
    ∃ k d,k ≤ (budget+17)*ans.2 ∧ WalkPrefix R code s k d ∧ state base xs d ∧
      d.input=s.input ∧ d.output=s.output++ans.1 ∧ I d ∧ frame protect s d := by
  induction fuel generalizing lo wid xs s with
  | zero=>
    let j:=Job.mk 0 lo wid
    have nonzero : wid≠0 := Nat.ne_of_gt h.2.2.2.2.1.2.1
    have cond : (ctrl baseCell).small R s.mem ∧ ptr.small R s.mem ∧ (ctrl baseCell).eval s.mem<ptr.eval s.mem := by
      obtain ⟨fl,space,bmax,len,safe,bs,top,_⟩:=h
      simp only [List.length_cons] at top
      have v:=baseV fl (by omega : base<R) bs;have p:=ptrV (by omega : 160 ≤ base+3*(xs.length+1)) (by omega : base+3*(xs.length+1)<R) top
      exact ⟨v.1,p.1,by rw [v.2,p.2];omega⟩
    obtain ⟨k,d,tm,ev,st,di,doo,ok,fr⟩:=nodeRun stable disjoint oracle j xs s h room inv
    let b:=test lo (lo+(wid-1))
    have step : WalkPrefix R code s (1+k) d:=by simpa using WalkPrefix.more ⟨cond.1,cond.2.1⟩ cond.2.2 ev (.nil d)
    cases hit : test lo (lo+(wid-1)) <;>
      exact ⟨_,d,by simpa [ReportingIntervals.bisect,nonzero,hit] using (show 1+k ≤ budget+17 by omega),step,
        by simpa [j,kids,hit] using st,di,by simpa [ReportingIntervals.bisect,nonzero,hit,j,hits] using doo,ok,fr⟩
  | succ f ih=>
    let j:=Job.mk (f+1) lo wid
    obtain ⟨fl,space,bmax,len,⟨ff,pos,mx⟩,initial⟩:=h
    have good : ready R base slots bound j xs s := ⟨fl,space,bmax,len,⟨ff,pos,mx⟩,initial⟩
    have cond : (ctrl baseCell).small R s.mem ∧ ptr.small R s.mem ∧ (ctrl baseCell).eval s.mem<ptr.eval s.mem := by
      have top:=initial.2.1;simp only [List.length_cons] at top
      have v:=baseV fl (by omega : base<R) initial.1;have p:=ptrV (by omega : 160 ≤ base+3*(xs.length+1)) (by omega : base+3*(xs.length+1)<R) top
      exact ⟨v.1,p.1,by rw [v.2,p.2];omega⟩
    obtain ⟨k,d,tm,ev,st,di,doo,ok,fr⟩:=nodeRun stable disjoint oracle j xs s good room inv
    have step : WalkPrefix R code s (1+k) d:=by simpa using WalkPrefix.more ⟨cond.1,cond.2.1⟩ cond.2.2 ev (.nil d)
    have nonzero : wid≠0:=Nat.ne_of_gt pos
    cases hit : test lo (lo+(wid-1)) with
    | false=>exact ⟨_,d,by simpa [ReportingIntervals.bisect,nonzero,hit] using (show 1+k ≤ budget+17 by omega),step,
        by simpa [j,kids,hit] using st,di,by simpa [ReportingIntervals.bisect,nonzero,hit,j,hits] using doo,ok,fr⟩
    | true=>
      by_cases last : wid=1
      · subst wid
        have hitOne : test lo lo=true := by simpa using hit
        exact ⟨_,d,by simpa [ReportingIntervals.bisect,hitOne,hit] using (show 1+k ≤ budget+17 by omega),step,
          by simpa [j,kids,hit] using st,di,by simpa [ReportingIntervals.bisect,hitOne,hit,j,hits] using doo,ok,fr⟩
      · have large : 1<wid := by change 0<wid at pos;omega
        have leftState : state base (j.left::j.right::xs) d := by simpa [kids,j,hit,large] using st
        have dOut : d.output=s.output := by simpa [j,hits,hit,show ¬wid≤1 by omega] using doo
        have jmax : lo+wid ≤ bound := mx
        have fmax : f+1<R := ff
        have leftReady : ready R base slots bound ⟨f,lo,wid/2⟩ (j.right::xs) d :=
          ⟨fl,space,bmax,by simp;omega,by change f<R ∧ 0<wid/2 ∧ lo+wid/2 ≤ bound;omega,leftState⟩
        obtain ⟨n,t,tn,path,pending,ti,to_,invT,frT⟩:=ih lo (wid/2) (j.right::xs) d leftReady (by simp;omega) ok
        have rightReady : ready R base slots bound ⟨f,lo+wid/2,wid-wid/2⟩ xs t :=
          ⟨fl,space,bmax,len,by change f<R ∧ 0<wid-wid/2 ∧ lo+wid/2+(wid-wid/2) ≤ bound;omega,pending⟩
        obtain ⟨m,u,um,following,final_,ui,uo,invU,frU⟩:=ih _ _ xs t rightReady (by omega) invT
        rw [ReportingIntervals.bisect];simp only [nonzero,hit,last,↓reduceIte] 
        refine ⟨_,u,?_,appendWalk step (appendWalk path following),final_,ui.trans (ti.trans di),?_,invU,?_⟩
        · simp only [Nat.mul_add,Nat.mul_one];omega
        · rw [uo,to_,dOut,List.append_assoc]
        · intro z hz;exact (frU z hz).trans ((frT z hz).trans (fr z hz))
private theorem beginRun (R base slots bound : ℕ) (j : Job) (s : NatState) (floor : 160 ≤ base) (room : base+3*slots<R)
    (len : 1 ≤ slots) (bb : bound<R) (sj : safeJob R bound j) (st : state base [] s)
    (fs : s.mem 57=j.fuel) (lo : s.mem 50=j.lo) (wid : s.mem 51=j.width) :
    ∃ d,BEval R start s 4 d ∧ state base [j] d ∧ d.input=s.input ∧ d.output=s.output ∧ localFrame base slots s d := by
  obtain ⟨bf,top,_⟩:=st
  simp at top
  obtain ⟨ff,pos,mx⟩:=sj
  let u:=s.put base j.fuel
  let v:=u.put (base+1) j.lo
  let t:=v.put (base+2) j.width
  let d:=t.put topCell (base+3)
  have f (i : ℕ) (small : i<160) : u.mem i=s.mem i := keep _ _ _ _ (by omega)
  have g (i : ℕ) (small : i<160) : v.mem i=s.mem i := (keep _ _ _ _ (by omega)).trans (f _ small)
  have h (i : ℕ) (small : i<160) : t.mem i=s.mem i := (keep _ _ _ _ (by omega)).trans (g _ small)
  have M1 : BEval R (.store ptr (reg 57)) s 1 u := storeV (ptrV floor (by omega) top) (by omega) (regV _ _ _ (by decide) ff fs)
  have M2 : BEval R (.store (ptr+1) (reg 50)) u 1 v := storeV (plusV (ptrV floor (by omega) ((f _ (by decide)).trans top)) (litV _ 1 (by omega)))
    (by omega) (regV _ _ _ (by decide) (by omega) ((f _ (by decide)).trans lo))
  have M3 : BEval R (.store (ptr+2) (reg 51)) v 1 t := storeV (plusV (ptrV floor (by omega) ((g _ (by decide)).trans top)) (litV _ 2 (by omega)))
    (by omega) (regV _ _ _ (by decide) (by omega) ((g _ (by decide)).trans wid))
  have M4 : BEval R (.store (.lit topCell) (ptr+3)) t 1 d := storeV (litV _ topCell (by change 156<R;omega)) (by decide)
    (plusV (ptrV floor (by omega) ((h _ (by decide)).trans top)) (litV _ 3 (by omega)))
  have data : j.stored base d.mem := by
    refine ⟨?_,?_,?_⟩
    · apply (keep t _ _ _ (by change base≠156;omega)).trans;apply (keep v _ _ _ (by omega)).trans
      apply (keep u _ _ _ (by omega)).trans;simp [u,NatState.put]
    · apply (keep t _ _ _ (by change base+1≠156;omega)).trans;apply (keep v _ _ _ (by omega)).trans;simp [v,NatState.put]
    · apply (keep t _ _ _ (by change base+2≠156;omega)).trans;simp [t,NatState.put]
  refine ⟨d,.seq M1 (.seq M2 (.seq M3 (.seq M4 (.skip _)))),
    ⟨(keep t _ _ _ (by decide)).trans ((h _ (by decide)).trans bf),by simp [d,NatState.put],by simpa [stackAt] using data⟩,rfl,rfl,?_⟩
  intro z no
  have ne : z≠topCell:=fun eq=>no (.inr (.inl eq))
  have away : ¬(base ≤ z ∧ z < base+3*slots):=fun he=>no (.inr (.inr he))
  exact (keep t _ _ _ ne).trans ((keep v _ _ _ (by omega)).trans ((keep u _ _ _ (by omega)).trans (keep s _ _ _ (by omega))))

private theorem execAll {R base slots bound budget : ℕ} {code : Cmd} {test : ℕ→ℕ→Bool} {I : NatState→Prop} {protect : ℕ→Prop}
    (stable : Supported I base slots) (disjoint : ∀z,protect z → ¬area base slots z)
    (oracle : Oracle R base slots bound budget code test I protect) (f lo wid : ℕ) (s : NatState) (floor : 160 ≤ base)
    (room : base+3*slots<R) (bb : bound<R) (height : f+1 ≤ slots) (interval : lo+wid ≤ bound)
    (st : state base [] s) (fs : s.mem 57=f) (low : s.mem 50=lo) (width : s.mem 51=wid) (inv : I s) :
    let ans:=ReportingIntervals.bisect test f lo wid
    ∃ k d,k ≤ 6+(budget+17)*ans.2 ∧ BEval R (program code) s k d ∧ state base [] d ∧
      d.input=s.input ∧ d.output=s.output++ans.1 ∧ I d ∧ frame protect s d := by
  intro ans
  have cond : (0:Expr).small R s.mem ∧ (reg 51).small R s.mem:=⟨by change 0<R;omega,(regV _ _ _ (by decide) (by omega) width).1⟩
  by_cases zero : wid=0
  · refine ⟨1,s,by omega,.no cond (by change s.mem 51 ≤ 0;omega) (.skip _),st,rfl,?_,inv,fun _ _=>rfl⟩
    cases f <;>simp [ans,zero,ReportingIntervals.bisect]
  · have sj : safeJob R bound ⟨f,lo,wid⟩ := by change f<R ∧ 0<wid ∧ lo+wid ≤ bound;omega
    obtain ⟨t,setup,init,ti,to_,fr⟩:=beginRun R base slots bound ⟨f,lo,wid⟩ s floor room (by omega) bb sj st fs low width
    have rdy : ready R base slots bound ⟨f,lo,wid⟩ [] t:=⟨floor,room,bb,by simpa using (by omega : 1 ≤ slots),sj,init⟩
    obtain ⟨n,d,tm,walked,empty,di,doo,ok,frame_⟩:=visit stable disjoint oracle f lo wid [] t rdy (by simpa) (stable _ _ inv fr)
    have top : d.mem topCell=base := by simpa using empty.2.1
    have p:=ptrV floor (by omega : base<R) top
    have a:=baseV floor (by omega : base<R) empty.1
    have loop:=finishWalk walked ⟨a.1,p.1⟩ (by rw [a.2,p.2])
    exact ⟨_,d,by dsimp only [ans];omega,.yes cond (by change 0<s.mem 51;omega) (.seq setup loop),empty,di.trans ti,by rw [doo,to_],ok,
      fun z hz=>(frame_ z hz).trans (fr z (disjoint z hz))⟩
private theorem roomProgram (code : Cmd) (ok : code.room) : (program code).room := by
  have ps : push.room := by norm_num [push,cmds,Cmd.room,Expr.need,fuel,width,lower,fromTop,ptr,ctrl] <;> decide
  have po : pop.room := by norm_num [pop,Cmd.room,Expr.need,ptr,ctrl] <;> decide
  have lf : leaf.room := ⟨by norm_num [Cmd.room,lower,fromTop,ptr,ctrl,Expr.need] <;>decide,po⟩
  have yes : positive.room := ⟨by norm_num [fuel,fromTop,ptr,ctrl,Expr.need] <;>decide,
    ⟨by norm_num [width,fromTop,ptr,ctrl,Expr.need] <;>decide,ps,lf⟩,lf⟩
  have nd : (node code).room := ⟨by norm_num [testArgs,Cmd.room,lower,width,fromTop,ptr,ctrl,Expr.need] <;>decide,ok,
    ⟨by norm_num [Expr.need],yes,po⟩⟩
  exact ⟨by norm_num [Expr.need],⟨by norm_num [start,cmds,Cmd.room,ptr,ctrl,Expr.need] <;>decide,
    by exact ⟨by norm_num [ptr,ctrl,Expr.need],nd⟩⟩,trivial⟩

theorem solution : TraversalSpec := by
  intro R base slots bound budget f lo wid code test I protect floor space capB height limit room stable obs protection oracle cmd ans pay
  have rm : cmd.room:=roomProgram code room
  have abstract_ (s : NatState) (args : initial base f lo wid s) (inv : I s) := execAll stable (fun z hz=>(protection _ hz).1) oracle f lo wid s floor space capB height limit args.1 args.2.1 args.2.2.1 args.2.2.2 inv
  refine ⟨rm,abstract_,?_⟩
  intro σ bits capEq wide P ω pc c pcEq at_ args inv
  obtain ⟨k,d,tm,ev,st,di,doo,ok,fr⟩:=abstract_ (observe c) args inv
  rw [capEq] at ev
  obtain ⟨n,num,endpc,match_,inter,peak⟩:=native_command_link cmd rm σ bits wide (observe c) d k ev P ω pc c pcEq at_ ⟨fun _ _=>rfl,rfl,rfl⟩
  have bs : (observe (run P ω c n)).mem baseCell=d.mem baseCell:=match_.mem _ (.inr (by decide))
  have top : (observe (run P ω c n)).mem topCell=d.mem topCell:=match_.mem _ (.inr (by decide))
  exact ⟨n,num.trans (Nat.mul_le_mul_left _ tm),endpc,⟨bs.trans st.1,top.trans st.2.1,trivial⟩,
    match_.input.trans di,match_.output.trans doo,obs d (observe _) ok match_.mem match_.input match_.output,
    fun z hz=>(match_.mem z (protection _ hz).2).trans (fr z hz),fun i hi=>(inter i hi).2.2,peak⟩
