-- Prove2me | solution 1 for DynApproxIdx.Main.native_fixed_scale_parse_row_commit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T22:05:54.60478+00:00
-- url     : https://prove2.me/submissions/2a972f7e-7590-40ec-987f-739a8087727d

import Definitions.hex_dd.hex_f0.Def_DynApproxIdx_Main_DirectoryParseRepair
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice
import Theorems.hex_d8.hex_e0.Thm_DynApproxIdx_Main_native_compiled_parse_replacement
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_e5.hex_c3.Thm_DynApproxIdx_Main_native_parse_replacement_tree
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.DirectoryParseRepair DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.MeasuredCompanionSweep
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
private def Same (s d : NatState) := ∀ j,128 ≤ j → d.mem j=s.mem j
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private theorem putSet {R r v : ℕ} {s : NatState} {e : Expr} (fit : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by subst v;exact .set fit
private theorem regFit {R i : ℕ} {m : ℕ→ℕ} (tiny : i < 64) (bound : m i < R) : (reg i).small R m := ⟨Or.inl tiny,bound⟩
private theorem nextSame {s d : NatState} (eq : Same s d) (r v : ℕ) (low : r<64) : Same s (d.put r v) :=
  fun j big=>(keep _ _ _ _ (by omega)).trans (eq j big)
private def Value (R : ℕ) (m : ℕ→ℕ) (e : Expr) (x : ℕ) := e.small R m ∧ e.eval m=x
private theorem addrWord {R addr v : ℕ} {s d : NatState} (eq : Same s d) (large : 128 ≤ addr) (size : addr<R) (val : s.mem addr=v) (vsize : v<R) :
    Value R d.mem (loadWord addr) v := by
  have atV:=(eq addr large).trans val
  exact ⟨⟨size,Or.inr large,atV.trans_lt vsize⟩,atV⟩
private theorem atSlot {R v ptr off : ℕ} {s d : NatState} (agree : Same s d) (key : d.mem 63=ptr) (base_ : 128 ≤ ptr) (up : ptr+off<R)
    (val : s.mem (ptr+off)=v) (good : v<R) : Value R d.mem (.load (reg 63+Expr.lit off)) v := by
  have addr : (reg 63+Expr.lit off).eval d.mem=ptr+off := by change d.mem 63+off=_;rw [key]
  have high : Outside 64 ((reg 63+Expr.lit off).eval d.mem) := by rw [addr];exact Or.inr (by omega)
  have vv : d.mem ((reg 63+Expr.lit off).eval d.mem)=v := by rw [addr,agree _ (by omega)];exact val
  exact ⟨⟨⟨regFit (by decide) (by omega),by change off<R;omega⟩,high,vv.trans_lt good⟩,vv⟩
private theorem plusVal {R x y : ℕ} {m : ℕ→ℕ} {a b : Expr} (l : Value R m a x) (r : Value R m b y) : Value R m (a+b) (x+y) := ⟨⟨l.1,r.1⟩,congrArg₂ Nat.add l.2 r.2⟩
private theorem multVal {R x y : ℕ} {m : ℕ→ℕ} {a b : Expr} (l : Value R m a x) (r : Value R m b y) : Value R m (a*b) (x*y) := ⟨⟨l.1,r.1⟩,congrArg₂ Nat.mul l.2 r.2⟩
private theorem litVal {R : ℕ} (m : ℕ→ℕ) (x : ℕ) (fit : x<R) : Value R m (.lit x) x := ⟨fit,rfl⟩
private theorem vreg {R : ℕ} (m : ℕ→ℕ) (r x : ℕ) (re : r<64) (fits : x<R) (val : m r=x) : Value R m (reg r) x := ⟨regFit re (val.trans_lt fits),val⟩
private theorem atSlot0 {R v ptr : ℕ} {s d : NatState} (agree : Same s d) (key : d.mem 63=ptr) (base_ : 128 ≤ ptr) (up : ptr<R)
    (val : s.mem ptr=v) (good : v<R) : Value R d.mem (.load (reg 63)) v := by
  have nv : d.mem (d.mem 63)=v := by rw [key,agree _ base_,val]
  exact ⟨⟨regFit (by decide) (key.trans_lt up),Or.inr (by change 128 ≤ d.mem 63;omega),nv.trans_lt good⟩,nv⟩
private theorem optUpper {B R top r : ℕ} {s : NatState} (x : Table) (root : optionPlaced B R top s r x) : s.mem r≤top := by
  cases x with
  | none=>change s.mem r=0 at root;omega
  | some t=>
    have extent (t : Bin) (g : placed B R top s.mem (s.mem r) t) : s.mem r+13 ≤ top := by cases t <;>exact g.2.1
    have g:=extent _ root;omega
private theorem facts {a : Arena} (ok : Enough a) :
    a.B<a.R ∧ 128 ≤ a.limit ∧ a.limit ≤ a.C ∧ a.C+32*a.limit+32 ≤ a.jobs ∧ a.jobs+a.limit+1<a.R ∧ a.heightBound+1<a.R := ok
private theorem nodeFields {B R hi m p} (t : Bin) (s : placed B R hi m p t) :
    128 ≤ p ∧ p+13 ≤ hi ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩
private theorem keys_unique {x y : OrderedNameTable.Key} (h : NativeOrderedLookup.parts x=NativeOrderedLookup.parts y) : x=y := by
  cases x <;> cases y <;> simp_all [NativeOrderedLookup.parts]
private theorem unique_shape {B R hi m p} (t : Bin) (s : SignatureArena.placed B R hi m p t) :
    ∀u,SignatureArena.placed B R hi m p u → t=u := by
  induction t generalizing p with
  | tip k id=>
    intro u found;have row:=(nodeFields _ s).2.2
    cases u with
    | tip key n=>
      have other:=(nodeFields _ found).2.2
      have n1 : m (p+1)=id := row 1
      have n2 : m (p+1)=n :=other 1
      have e1 : m (p+2)=(NativeOrderedLookup.parts k).1 := row 2
      have e2 : m (p+2)=(NativeOrderedLookup.parts key).1 :=other 2
      have f1 : m (p+3)=(NativeOrderedLookup.parts k).2.1 := row 3
      have f2 : m (p+3)=(NativeOrderedLookup.parts key).2.1 :=other 3
      have g1 : m (p+4)=(NativeOrderedLookup.parts k).2.2 := row 4
      have g2 : m (p+4)=(NativeOrderedLookup.parts key).2.2 :=other 4
      obtain rfl : k=key := keys_unique (Prod.ext (e1.symm.trans e2) (Prod.ext (f1.symm.trans f2) (g1.symm.trans g2)))
      rw [n1.symm.trans n2]
    | fork ar a b=>have x : m p=0 :=row 0;have y : m p=1 :=(nodeFields _ found).2.2 0;omega
  | fork ar a b ia ib=>
    intro u found;have row:=(nodeFields _ s).2.2
    cases u with
    | tip k n=>have x : m p=1 :=row 0;have y : m p=0 :=(nodeFields _ found).2.2 0;omega
    | fork n x y=>
      have l:=ia s.2.2.2.1 x found.2.2.2.1
      have r:=ib s.2.2.2.2 y found.2.2.2.2
      have e : m (p+7)=ar := row 7;have f : m (p+7)=n :=(nodeFields _ found).2.2 7
      rw [l,r,e.symm.trans f]

private theorem place_copy {B R top later : ℕ} {m m' : ℕ→ℕ} {p : ℕ} (t : Bin) (heap : placed B R top m p t) (grow : top ≤ later)
    (same : ∀j,128 ≤ j → j<top → m' j=m j) : placed B R later m' p t := by
  induction t generalizing p with
  | tip k id=>
    obtain ⟨lo,hi,row,rest⟩:=heap
    refine ⟨lo,by omega,?_,rest⟩
    intro j;have size:=j.isLt;rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega)];exact row j
  | fork ar a b ia ib=>
    obtain ⟨lo,hi,row,ls,rs⟩:=heap
    have l:=same (p+5) (by omega) (by omega);have r:=same (p+6) (by omega) (by omega)
    refine ⟨lo,by omega,?_,by rw [l];exact ia ls,by rw [r];exact ib rs⟩
    intro j;have size:=j.isLt;rw [same _ (by omega) (by omega),l,r];exact row j

private theorem rec_copy {mode : Pass} {B R top C p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    (rec : atRecord mode C m p t) (source : ∀j,128 ≤ j → j<top → m' j=m j)
    (slots : ∀j,1 ≤ j → j ≤ 18 → m' (base C p+j)=m (base C p+j)) : atRecord mode C m' p t := by
  have P:=nodeFields t heap
  refine ⟨?_,?_⟩
  · intro j;have sz:=j.isLt
    have id : viewPtr C p+j=base C p+(1+j) := by unfold viewPtr;omega
    rw [source (p+5) (by omega) (by omega),source (p+6) (by omega) (by omega),id,slots _ (by omega) (by omega),←id];exact rec.1 j
  · intro j hi
    have size : j<9 := hi
    have id : base C p+10+j=base C p+(10+j) := by omega
    rw [id,slots _ (by omega) (by omega),←id];exact rec.2 j hi

private theorem kids_copy {B R top p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    {done later : Finset ℕ} (child : children m p done t) (incl : done ⊆ later)
    (source : ∀j,128 ≤ j → j<top → m' j=m j) : children m' p later t := by
  cases t with
  | tip _ _=>trivial
  | fork ar a b=>
    have H:=nodeFields _ heap
    change m' (p+5)∈later ∧ m' (p+6)∈later
    rw [source _ (by omega) (by omega),source _ (by omega) (by omega)]
    exact ⟨incl child.1,incl child.2⟩

private theorem priorHealthy {mode : Pass} {a : Arena} {lo hi : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (grow : lo ≤ hi) (source : ∀j,128 ≤ j → j<lo → m' j=m j)
    (slots : ∀p,p<lo → ∀j,1 ≤ j → j ≤ 18 → m' (base a.C p+j)=m (base a.C p+j)) :
    ∀p∈done,∃t,placed a.B a.R hi m' p t ∧ atRecord mode a.C m' p t ∧ children m' p done t := by
  intro p h;obtain ⟨t,heap,rec,c⟩:=health.1 p h;have P:=nodeFields t heap
  exact ⟨t,place_copy t heap grow source,rec_copy t heap rec source (slots p (by omega)),kids_copy t heap c (fun _ x=>x) source⟩


private theorem heapReady {mode : Pass} {a : Arena} {top : ℕ} {s d : NatState} {old : Finset ℕ} (h : Healthy mode a top s.mem old) (eq : Same s d) (en : Enough a) : Healthy mode a top d.mem old := by
  obtain ⟨_,_,_,_,_,_⟩:=facts en
  refine ⟨priorHealthy h le_rfl (fun j lo _=>eq j lo) (fun p _ i _ _=>eq _ (by unfold base;omega)),?_,?_⟩
  · intro p cap;exact (eq _ (by unfold base;omega)).trans (h.2.1 p cap)
  · intro p curr cap;exact (eq _ (by unfold base;omega)).trans (h.2.2 p curr cap)

private theorem prep (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (w : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (old : Finset ℕ) (s : NatState)
    (input : DirectoryParseRepair.Input mode a j H D top U q row x i n w side rs old s) :
    ∃ k d,k ≤ 13 ∧ BEval a.R prepare s k d ∧ d.input=s.input ∧ d.output=s.output ∧ Same s d ∧
      NativeCompiledParseEdit.Input mode a top q (sideBase U H row) x i n w side rs old d := by
  obtain ⟨ctr,hh,dd,oldTop,sz,cut,remv,arr,count,rowData⟩:=input.control
  let ptr:=rowAddress D j
  have enough:=facts input.arena;have bound0:=input.capacity;have lo:=input.floor;have jh:=input.ordinal;have dir:=input.directory
  have hhsize:=input.heightBudget;have limit:=input.heapSize;have jobs:=input.jobs;have comp:=input.modeCompanion
  have ptr1 : 128 ≤ ptr := by unfold ptr rowAddress;omega
  have pfit : ptr+5 ≤ top := by unfold ptr rowAddress;unfold minSource at lo;omega
  have topFit : top < a.R := by omega
  have src : s.mem ptr=row.source := rowData 0
  have sid : s.mem (ptr+3)=row.side := rowData 3
  have compan : s.mem (ptr+4)=row.companion := rowData 4
  have sfit : row.source < a.R := (src ▸ optUpper x input.tree).trans_lt topFit
  have bfit := input.bitFit;have srcBuf:=input.bufFit;have cnt:=input.rowsFit;have ci:=input.cut;have cn:=input.remove
  have oldside : row.side < a.R := by by_cases z : row.side=0;omega;simpa [sideBase,z] using bfit
  have inode : ∀{d : NatState},Same s d → Value a.R d.mem slotExpr ptr := by
    intro d ag;exact plusVal (addrWord ag (by decide) (by change 132<a.R;omega) dd (by unfold minSource at lo;omega))
      (multVal (litVal _ 5 (by omega)) (addrWord ag (by decide) (by change 142<a.R;omega) ctr (by omega)))
  have srct (d : NatState) (ag : Same s d) (ptr_ : d.mem 63=ptr) : Value a.R d.mem (.load (reg 63)) row.source := atSlot0 ag ptr_ ptr1 (by omega) src sfit
  have s0 : Same s s := fun _ _=>rfl
  let y1:=s.put 63 (ptr)
  have E1 : Value a.R s.mem (slotExpr) (ptr) := inode s0
  have M1 : BEval a.R (.set 63 (slotExpr)) s 1 y1 := putSet E1.1 E1.2
  have S1 : Same s y1 := nextSame s0 _ _ (by decide)
  let y2:=y1.put 44 (row.source)
  have E2 : Value a.R y1.mem (.load (reg 63)) (row.source) := srct _ S1 (by simp [y1,NatState.put])
  have M2 : BEval a.R (.set 44 (.load (reg 63))) y1 1 y2 := putSet E2.1 E2.2
  have S2 : Same s y2 := nextSame S1 _ _ (by decide)
  let y3:=y2.put 45 (i)
  have E3 : Value a.R y2.mem (loadWord cutCell) (i) := addrWord S2 (by decide) (by change 145<a.R;omega) cut ci
  have M3 : BEval a.R (.set 45 (loadWord cutCell)) y2 1 y3 := putSet E3.1 E3.2
  have S3 : Same s y3 := nextSame S2 _ _ (by decide)
  let y4:=y3.put 46 (row.side)
  have E4 : Value a.R y3.mem (.load (reg 63+3)) (row.side) := atSlot (off:=3) S3 (by simp [y3,y2,y1,NatState.put]) ptr1 (by omega) sid oldside
  have M4 : BEval a.R (.set 46 (.load (reg 63+3))) y3 1 y4 := putSet E4.1 E4.2
  have S4 : Same s y4 := nextSame S3 _ _ (by decide)
  let y5:=y4.put 47 (n)
  have E5 : Value a.R y4.mem (loadWord removeCell) (n) := addrWord S4 (by decide) (by change 146<a.R;omega) remv cn
  have M5 : BEval a.R (.set 47 (loadWord removeCell)) y4 1 y5 := putSet E5.1 E5.2
  have S5 : Same s y5 := nextSame S4 _ _ (by decide)
  let y6:=y5.put 48 (row.companion)
  have E6 : Value a.R y5.mem (.load (reg 63+4)) (row.companion) := atSlot (off:=4) S5 (by simp [y5,y4,y3,y2,y1,NatState.put]) ptr1 (by omega) compan (by omega)
  have M6 : BEval a.R (.set 48 (.load (reg 63+4))) y5 1 y6 := putSet E6.1 E6.2
  have S6 : Same s y6 := nextSame S5 _ _ (by decide)
  let y7:=y6.put 49 (H)
  have E7 : Value a.R y6.mem (loadWord (header+5)) (H) := addrWord S6 (by decide) (by change 133<a.R;omega) hh (by omega)
  have M7 : BEval a.R (.set 49 (loadWord (header+5))) y6 1 y7 := putSet E7.1 E7.2
  have S7 : Same s y7 := nextSame S6 _ _ (by decide)
  let y8:=y7.put 57 (q+6*rs.length)
  have E8 : Value a.R y7.mem (loadWord arrayCell+6*loadWord lengthCell) (q+6*rs.length) := plusVal (addrWord S7 (by decide) (by change 147<a.R;omega) arr (by omega)) (multVal (litVal _ 6 (by omega)) (addrWord S7 (by decide) (by change 148<a.R;omega) count (by omega)))
  have M8 : BEval a.R (.set 57 (loadWord arrayCell+6*loadWord lengthCell)) y7 1 y8 := putSet E8.1 E8.2
  have S8 : Same s y8 := nextSame S7 _ _ (by decide)
  let y9:=y8.put 58 (q)
  have E9 : Value a.R y8.mem (loadWord arrayCell) (q) := addrWord S8 (by decide) (by change 147<a.R;omega) arr (by omega)
  have M9 : BEval a.R (.set 58 (loadWord arrayCell)) y8 1 y9 := putSet E9.1 E9.2
  have S9 : Same s y9 := nextSame S8 _ _ (by decide)
  let y10:=y9.put 59 (67*U)
  have E10 : Value a.R y9.mem (67*loadWord (header+7)) (67*U) := multVal (litVal _ 67 (by omega)) (addrWord S9 (by decide) (by change 135<a.R;omega) sz (by omega))
  have M10 : BEval a.R (.set 59 (67*loadWord (header+7))) y9 1 y10 := putSet E10.1 E10.2
  have S10 : Same s y10 := nextSame S9 _ _ (by decide)
  let y11:=y10.put 6 (top)
  have E11 : Value a.R y10.mem (loadWord (header+8)) (top) := addrWord S10 (by decide) (by change 136<a.R;omega) oldTop topFit
  have M11 : BEval a.R (.set 6 (loadWord (header+8))) y10 1 y11 := putSet E11.1 E11.2
  have S11 : Same s y11 := nextSame S10 _ _ (by decide)
  have init : BEval a.R (setAll args) s 11 y11 := .seq M1 (.seq M2 (.seq M3 (.seq M4 (.seq M5 (.seq M6 (.seq M7 (.seq M8 (.seq M9 (.seq M10 (.seq M11 (.skip _)))))))))))
  let z:=y11.put 46 (sideBase U H row)
  have origSide : y11.mem 46=row.side := by simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put]
  have originalH : y11.mem 49=H := by simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put]
  have sizeSrc:=addrWord S11 (by decide : 128 ≤ header+7) (by change 135<a.R;omega) sz (by omega : U<a.R)
  have ftest : (reg 46).small a.R y11.mem ∧ (1:Expr).small a.R y11.mem := ⟨regFit (by decide) (by omega),by change 1<a.R;omega⟩
  have adapted : ∃ t d,t ≤ 2 ∧ BEval a.R (.ifLt (reg 46) 1 (.set 46 ((71+reg 49)*loadWord (header+7))) .skip) y11 t d ∧ d.input=s.input ∧ d.output=s.output ∧ Same s d ∧ d.mem 46=sideBase U H row ∧ ∀r,r≠46 → d.mem r=y11.mem r := by
    by_cases zero : row.side=0
    · have value : Value a.R y11.mem ((71+reg 49)*loadWord (header+7)) (sideBase U H row) := by
        rw [sideBase,if_pos zero];exact multVal (plusVal (litVal _ 71 (by omega)) (vreg _ _ _ (by decide) (by omega) originalH)) sizeSrc
      exact ⟨2,z,by decide,.yes ftest (by change y11.mem 46<1;omega) (putSet value.1 value.2),rfl,rfl,nextSame S11 _ _ (by decide),by simp [z,NatState.put],fun r ne=>keep _ _ _ _ ne⟩
    · exact ⟨1,y11,by decide,.no ftest (by change 1 ≤ y11.mem 46;omega) (.skip _),rfl,rfl,S11,by simpa [sideBase,zero] using origSide,fun _ _=>rfl⟩
  obtain ⟨cost,d,tm,choice,di,doo,agree,physicalSide,remain⟩:=adapted
  have root44 : d.mem 44=s.mem ptr := (remain _ (by decide)).trans ((by simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put] : y11.mem 44=row.source).trans src.symm)
  refine ⟨11+cost,d,by omega,.seq init choice,di,doo,agree,⟨input.arena,by omega,input.capacity,input.bufferBeyond,input.sideBeyond,input.bufFit,input.bitFit,input.rowsFit,input.count,input.cut,input.remove,input.text,input.height,input.sourceKind,input.sound,?_,heapReady input.ready agree input.arena,?_,input.entries,?_,?_,?_,?_,physicalSide,?_,?_,?_,?_,?_,?_⟩⟩
  · cases x with
    | none=>exact root44.trans input.tree
    | some t=>change placed a.B a.R top d.mem (d.mem 44) (SignatureArena.encode t);rw [root44];exact place_copy _ input.tree le_rfl (fun j h _=>agree j h)
  · cases x with
    | none=>trivial
    | some t=>change d.mem 44∈old;rw [root44];exact input.root
  · intro r hr
    exact (agree _ (by have bound_:=input.sideBeyond;omega)).trans (input.bits r hr)
  · intro l hl;exact (agree _ (by have bound_:=input.bufferBeyond;omega)).trans (input.inputWords l hl)
  · rw [remain 6 (by decide)];simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put,comp,hhsize,jobs]
  · rw [remain 45 (by decide)];simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put,comp,hhsize,jobs]
  · rw [remain 47 (by decide)];simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put,comp,hhsize,jobs]
  · rw [remain 48 (by decide)];simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put,comp,hhsize,jobs]
  · rw [remain 49 (by decide)];simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put,comp,hhsize,jobs]
  · rw [remain 57 (by decide)];simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put,comp,hhsize,jobs]
  · rw [remain 58 (by decide)];simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put,comp,hhsize,jobs]
  · rw [remain 59 (by decide)];simp [y11,y10,y9,y8,y7,y6,y5,y4,y3,y2,y1,NatState.put,comp,hhsize,jobs]

private def upperTree (low : ℕ) (m : ℕ→ℕ) (p : ℕ) : Bin→Prop
  | .tip ..=>low ≤ p
  | .fork _ a b=>low ≤ p ∧ upperTree low m (m (p+5)) a ∧ upperTree low m (m (p+6)) b
private theorem upper_ready {low mode a top m old p} (health : Healthy mode a top m old) (high : highReady low old) (t : Bin)
    (repr : placed a.B a.R top m p t) (ready : p∈old) : upperTree low m p t := by
  obtain ⟨z,reprZ,_,kids⟩:=health.1 p ready;obtain rfl:=unique_shape t repr z reprZ
  cases t with
  | tip k id=>exact high _ ready
  | fork deg a b=>exact ⟨high _ ready,upper_ready health high a repr.2.2.2.1 kids.1,upper_ready health high b repr.2.2.2.2 kids.2⟩
termination_by t
private theorem place_above {low B R top m m' p} (t : Bin) (repr : placed B R top m p t) (high : upperTree low m p t)
    (same : ∀j,low ≤ j → m' j=m j) : placed B R top m' p t := by
  induction t generalizing p with
  | tip k id=>
    refine ⟨repr.1,repr.2.1,?_,repr.2.2.2⟩
    change low≤p at high;intro i;rw [same _ (by omega),same (p+5) (by omega),same (p+6) (by omega)];exact repr.2.2.1 i
  | fork ar a b ia ib=>
    obtain ⟨here,lh,rh⟩:=high
    have l:=same (p+5) (by omega);have r:=same (p+6) (by omega)
    refine ⟨repr.1,repr.2.1,?_,by rw [l];exact ia repr.2.2.2.1 lh,by rw [r];exact ib repr.2.2.2.2 rh⟩
    intro i;rw [same _ (by omega),l,r];exact repr.2.2.1 i
private theorem cache_above {low mode a top m m' old} (health : Healthy mode a top m old) (high : highReady low old) (en : Enough a)
    (limit : low ≤ a.limit) (same : ∀j,low ≤ j → m' j=m j) : Healthy mode a top m' old := by
  have room:=facts en
  refine ⟨?_,fun p hp=>(same _ (by unfold base;omega)).trans (health.2.1 p hp),fun p start hp=>(same _ (by unfold base;omega)).trans (health.2.2 p start hp)⟩
  intro p set;have lower:=high p set
  obtain ⟨t,repr,record,kids⟩:=health.1 p set
  refine ⟨t,place_above _ repr (upper_ready health high t repr set) same,⟨?_,?_⟩,?_⟩
  · intro j;rw [same, same (p+5) (by omega),same (p+6) (by omega)];exact record.1 j
    unfold viewPtr base;omega
  · intro j hj;exact (same _ (by unfold base;omega)).trans (record.2 j hj)
  · cases t with
    | tip k id=>trivial
    | fork ar b c=>change m' (p+5)∈old ∧ m' (p+6)∈old;rw [same _ (by omega),same _ (by omega)];exact kids

private theorem measured_above {low mode a top m m' old p} (health : Healthy mode a top m old) (high : highReady low old) (en : Enough a)
    (limit : low ≤ a.limit) (same : ∀j,low ≤ j → m' j=m j) (t : Bin) (heap : placed a.B a.R top m p t) (ready : p∈old)
    (stored : MeasuredAnchorRAMLookup.stored a.R m (viewPtr a.C p) (weighted t)) :
    MeasuredAnchorRAMLookup.stored a.R m' (viewPtr a.C p) (weighted t) := by
  have room:=facts en
  obtain ⟨known,rep,record,kids⟩:=health.1 p ready;obtain rfl:=unique_shape t heap known rep
  let addr:=viewPtr a.C p;have addrHigh : low≤addr := by unfold addr viewPtr base;omega
  have sameAt (j : ℕ) : m' (addr+j)=m (addr+j) := same _ (by omega)
  have here : m' addr=m addr := same _ addrHigh
  have fields {p} (v : MeasuredAnchorRAMLookup.Tree) (ready : MeasuredAnchorRAMLookup.stored a.R m p v) : 128 ≤ p ∧ p+8<a.R ∧ ∀dim,m (p+5+dim.field)=MeasuredAnchorRAMLookup.weight dim v ∧ MeasuredAnchorRAMLookup.weight dim v<a.R := by cases v <;>exact ready.1
  have P0 : ∀ (dim : MeasuredAnchorRAMLookup.Axis),m' (addr+5+dim.field)=MeasuredAnchorRAMLookup.weight dim (weighted t) ∧ MeasuredAnchorRAMLookup.weight dim (weighted t)<a.R := by
    intro dim;rw [same _ (by omega)];exact (fields _ stored).2.2 dim
  cases t with
  | tip k id=>
    obtain ⟨tag,f,s,fs,ss⟩:=stored.2
    exact ⟨⟨stored.1.1,stored.1.2.1,P0⟩,here.trans tag,(sameAt 4).trans f,(sameAt 5).trans s,fs,ss⟩
  | fork ar l r=>
    obtain ⟨tag,cols,mainL,mainR⟩:=stored.2
    have cl : m (addr+4)=viewPtr a.C (m (p+5)) := record.1 4
    have cr : m (addr+5)=viewPtr a.C (m (p+6)) := record.1 5
    refine ⟨⟨stored.1.1,stored.1.2.1,P0⟩,here.trans tag,fun dim=>(sameAt dim.field).trans (cols dim),?_,?_⟩
    · change MeasuredAnchorRAMLookup.stored _ _ (m' (addr+4)) _;rw [sameAt,cl]
      exact measured_above health high en limit same l heap.2.2.2.1 kids.1 (cl ▸ mainL)
    · change MeasuredAnchorRAMLookup.stored _ _ (m' (addr+5)) _;rw [sameAt,cr]
      exact measured_above health high en limit same r heap.2.2.2.2 kids.2 (cr ▸ mainR)
termination_by t

private theorem committedResult {low mode a top words done} (x : Table) (s d : NatState) (g : NativeMeasuredSplice.Result mode a top words x done s)
    (cursor : d.mem 6=s.mem 6) (root : d.mem 54=s.mem 54) (high : highReady low done) (en : Enough a) (limit : low ≤ a.limit) (same : ∀j,low ≤ j → d.mem j=s.mem j) :
    NativeMeasuredSplice.Result mode a top words x done d := by
  obtain ⟨where_,source,ready,health,lookup⟩:=g
  have room:=facts en
  refine ⟨cursor.trans where_,?_,?_,cache_above health high en limit same,?_⟩
  · cases x with
    | none=>exact root.trans source
    | some t=>change placed _ _ _ d.mem (d.mem 54) _;rw [root];exact place_above _ source (upper_ready health high _ source ready) same
  · cases x with
    | none=>trivial
    | some t=>change d.mem 54∈done;rw [root];exact ready
  · cases x with
    | none=>exact root.trans lookup
    | some t=>
      change MeasuredAnchorRAMLookup.stored _ _ (viewPtr a.C (d.mem 54)) _ ∧ NativeParseInfo.stored _ (base a.C (d.mem 54)) _
      rw [root];refine ⟨measured_above health high en limit same _ source ready lookup.1,?_⟩
      intro i hi;exact (same _ (by unfold base;omega)).trans (lookup.2 i hi)

private theorem rawList (t : Node) : (SignatureArena.encode t).raw.entries=t.contents := by
  induction t with
  | leaf e cache=>rfl
  | two h n v x y ia ib=>exact congrArg₂ List.append ia ib
  | three h n v x y z ia ib ic=>change _++(_++_)=_++_++_;rw [ia,ib,ic,List.append_assoc]
private theorem bRows (t : Bin) : MeasuredAnchorRAMLookup.weight .rows (weighted t)=t.raw.entries.length := by
  induction t with
  | tip k id=>rfl
  | fork deg a b ia ib=>simp only [weighted,MeasuredAnchorRAMLookup.weight,Bin.raw,NativeOrderedLookup.Shape.entries,List.length_append,ia,ib]
private theorem popWord {B R top m p} (t : Bin) (physical : placed B R top m p t) : m (p+12)=t.raw.entries.length := by
  cases t <;>exact physical.2.2.1 12
private theorem cardinality {mode a old top words} (x : Table) (s : NatState) (g : NativeMeasuredSplice.Result mode a top words x old s) :
    let p:=s.mem 54;let N:=(flatten x).length
    (p=0 ∧ N=0) ∨ (128 ≤ p ∧ p+13 ≤ top+words ∧ s.mem (p+12)=N ∧ N<a.R) := by
  obtain ⟨_,repr,_,_,lookup⟩:=g
  cases x with
  | none=>exact Or.inl ⟨repr,rfl⟩
  | some t=>
    have bounds:=nodeFields _ repr
    have a1 : MeasuredAnchorRAMLookup.weight .rows (weighted (SignatureArena.encode t))<a.R := by
      have head {p} (v : MeasuredAnchorRAMLookup.Tree) (h : MeasuredAnchorRAMLookup.stored a.R s.mem p v) : MeasuredAnchorRAMLookup.weight .rows v<a.R := by cases v <;>exact (h.1.2.2 _).2
      exact head _ lookup.1
    have N : (flatten (some t)).length=(SignatureArena.encode t).raw.entries.length := by simp [flatten,rawList]
    exact Or.inr ⟨bounds.1,bounds.2.1,(popWord _ repr).trans N.symm,by rw [N,←bRows];exact a1⟩

private theorem bindStore {R i v : ℕ} {a e : Expr} {s : NatState} (addr : Value R s.mem a i) (ext : Outside 64 i) (value : Value R s.mem e v) :
    BEval R (.store a e) s 1 (s.put i v) := by
  have consider : BEval R (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem)) := .store addr.1 (addr.2 ▸ ext) value.1
  rwa [addr.2,value.2] at consider

private theorem publishRow (mode : Pass) (a : Arena) (j H D top words : ℕ) (x : Table) (done : Finset ℕ) (s : NatState) (row : PassRow)
    (bounds : Enough a) (allocated : top+words ≤ a.limit) (jH : j<H) (Dir : 160 ≤ D) (floor : minSource D H ≤ top)
    (high : highReady (minSource D H) done) (valid : NativeMeasuredSplice.Result mode a top words x done s)
    (directoryData : rowAt s.mem D j row) (start : s.mem passCell=j) (dirAddr : s.mem (header+4)=D) (layerCount : s.mem (header+5)=H) :
    ∃ d,BEval a.R publish s 7 d ∧ d.input=s.input ∧ d.output=s.output ∧
      after j H D (top+words) {row with source:=s.mem 54,population:=(flatten x).length} d.mem ∧
      d.mem 54=s.mem 54 ∧ NativeMeasuredSplice.Result mode a top words x done d ∧
      ∀t,t≠55 → t≠63 → t≠passCell → t≠header+8 → t≠rowAddress D j → t≠rowAddress D j+1 → d.mem t=s.mem t := by
  let ptr:=rowAddress D j;let p:=s.mem 54;let N:=(flatten x).length
  have en:=facts bounds;have ptrBase : 160 ≤ ptr := by unfold ptr rowAddress;omega
  have floor0 : ptr+5 ≤ minSource D H := by unfold ptr rowAddress minSource;omega
  have floorVal : minSource D H=D+5*H+32 := rfl
  have aperture : D<a.R ∧ j<a.R ∧ ptr+4<a.R ∧ j+1<a.R ∧ top+words<a.R := by omega
  have args : Value a.R s.mem slotExpr ptr := plusVal (addrWord (fun _ _=>rfl) (by decide) (by change 132<a.R;omega) dirAddr aperture.1)
    (multVal (litVal _ 5 (by omega)) (addrWord (fun _ _=>rfl) (by decide) (by change 142<a.R;omega) start aperture.2.1))
  let u:=s.put 63 ptr;let v:=u.put 55 N
  have move : BEval a.R (.set 63 slotExpr) s 1 u := putSet args.1 args.2
  have uroot : u.mem 54=p := by simp [u,p,NatState.put]
  have cards:=cardinality x s valid
  change (p=0 ∧ N=0) ∨ (128 ≤ p ∧ p+13 ≤ top+words ∧ s.mem (p+12)=N ∧ N<a.R) at cards
  have boundP : p<a.R := by rcases cards with h|h <;>omega
  have boundN : N<a.R := by rcases cards with h|h <;>omega
  have test : (0:Expr).small a.R u.mem ∧ (reg 54).small a.R u.mem := ⟨by change 0<a.R;omega,regFit (by decide) (by omega)⟩
  have sel : BEval a.R countRoot u 2 v := by
    rcases cards with ⟨zero,size⟩|⟨big,span,field,fit⟩
    · exact .no test (by change u.mem 54 ≤ 0;omega) (putSet (e:=(0:Expr)) (s:=u) (r:=55) (by change 0<a.R;omega) size.symm)
    · have value : Value a.R u.mem (.load (reg 54+12)) N := by
        have off : Value a.R u.mem (reg 54+12) (p+12) := plusVal (vreg _ _ _ (by decide) boundP uroot) (litVal u.mem 12 (by omega : 12<a.R))
        have read_ : u.mem ((reg 54+12).eval u.mem)=N := by change u.mem (u.mem 54+12)=N;rw [uroot];exact (keep _ _ _ _ (by omega)).trans field
        exact ⟨⟨off.1,by change Outside 64 (u.mem 54+12);rw [uroot];exact Or.inr (by omega),read_.trans_lt fit⟩,read_⟩
      exact .yes test (by change 0<u.mem 54;omega) (putSet value.1 value.2)
  let a1:=v.put ptr p;let a2:=a1.put (ptr+1) N;let a3:=a2.put (header+8) (top+words);let d:=a3.put passCell (j+1)
  have rootptr : v.mem 63=ptr := by simp [v,u,NatState.put]
  have rootVal : v.mem 54=p := by simp [v,u,p,NatState.put]
  have w1 : BEval a.R (.store (reg 63) (reg 54)) v 1 a1 := bindStore (vreg _ _ _ (by decide) (by omega) rootptr) (Or.inr (by omega)) (vreg _ _ _ (by decide) boundP rootVal)
  have baseP : a1.mem 63=ptr := (keep _ _ _ _ (by omega)).trans rootptr
  have valN : a1.mem 55=N := (keep _ _ _ _ (by omega)).trans (by simp [v,NatState.put])
  have w2 : BEval a.R (.store (reg 63+1) (reg 55)) a1 1 a2 := bindStore (plusVal (vreg _ _ _ (by decide) (by omega) baseP) (litVal _ 1 (by omega))) (Or.inr (by omega)) (vreg _ _ _ (by decide) boundN valN)
  have free : a2.mem 6=top+words := (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by decide)).trans ((keep _ _ _ _ (by decide)).trans valid.1)))
  have w3 : BEval a.R (.store (.lit (header+8)) (reg 6)) a2 1 a3 := bindStore (litVal _ _ (by change 136<a.R;omega)) (Or.inr (by decide)) (vreg _ _ _ (by decide) (by omega) free)
  have stage : a3.mem passCell=j := by
    change a3.mem 142=j
    exact (keep _ _ _ _ (by decide)).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by decide)).trans ((keep _ _ _ _ (by decide)).trans start))))
  have w4 : BEval a.R (.store (.lit passCell) (loadWord passCell+1)) a3 1 d := bindStore (litVal _ _ (by change 142<a.R;omega)) (Or.inr (by decide))
    (plusVal (addrWord (fun _ _=>rfl) (by decide) (by change 142<a.R;omega) stage (by omega)) (litVal _ 1 (by omega)))
  have action : BEval a.R publish s 7 d := .seq move (.seq sel (.seq w1 (.seq w2 (.seq w3 w4))))
  have frame (t : ℕ) (m1 : t≠55) (m2 : t≠63) (m3 : t≠passCell) (m4 : t≠header+8) (m5 : t≠ptr) (m6 : t≠ptr+1) : d.mem t=s.mem t :=
    (keep _ _ _ _ m3).trans ((keep _ _ _ _ m4).trans ((keep _ _ _ _ m6).trans ((keep _ _ _ _ m5).trans ((keep _ _ _ _ m1).trans (keep _ _ _ _ m2)))))
  have outside (i : ℕ) (lo : minSource D H ≤ i) : d.mem i=s.mem i := frame i (by omega) (by omega) (by change i≠142;omega) (by change i≠136;omega) (by omega) (by omega)
  have keep54:=frame 54 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  refine ⟨d,action,rfl,rfl,⟨by simp [d,NatState.put],?_,?_,?_,?_⟩,keep54,committedResult x s d valid (frame 6 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)) keep54 high bounds (by omega) outside,frame⟩
  · exact (frame _ (by decide) (by decide) (by decide) (by decide) (by change 133≠ptr;omega) (by change 133≠ptr+1;omega)).trans layerCount
  · exact (frame _ (by decide) (by decide) (by decide) (by decide) (by change 132≠ptr;omega) (by change 132≠ptr+1;omega)).trans dirAddr
  · exact (keep _ _ _ _ (by decide)).trans (by simp [a3,NatState.put])
  · intro l;fin_cases l
    · change d.mem ptr=p
      exact (keep _ _ _ _ (by change ptr≠142;omega)).trans ((keep _ _ _ _ (by change ptr≠136;omega)).trans ((keep _ _ _ _ (by omega)).trans (by simp [a1,NatState.put])))
    · change d.mem (ptr+1)=N
      exact (keep _ _ _ _ (by change ptr+1≠142;omega)).trans ((keep _ _ _ _ (by change ptr+1≠136;omega)).trans (by simp [a2,NatState.put]))
    · exact (frame (ptr+2) (by omega) (by omega) (by change ptr+2≠142;omega) (by change ptr+2≠136;omega) (by omega) (by omega)).trans (directoryData 2)
    · exact (frame (ptr+3) (by omega) (by omega) (by change ptr+3≠142;omega) (by change ptr+3≠136;omega) (by omega) (by omega)).trans (directoryData 3)
    · exact (frame (ptr+4) (by omega) (by omega) (by change ptr+4≠142;omega) (by change ptr+4≠136;omega) (by omega) (by omega)).trans (directoryData 4)


private theorem boundedReg (r : ℕ) (large : 128 ≤ r) :
    r∉NativeMeasuredSplice.registers ∧ r∉NativeReplacementTree.regs ∧ r∉({50,51,52,53,57,58,60}:Finset ℕ) := by
  have one : NativeMeasuredSplice.registers⊆Finset.range 64 := by decide
  have two : NativeReplacementTree.regs⊆Finset.range 64 := by decide
  have three : ({50,51,52,53,57,58,60}:Finset ℕ)⊆Finset.range 64 := by decide
  exact ⟨fun h=>by have x:=Finset.mem_range.mp (one h);omega,fun h=>by have x:=Finset.mem_range.mp (two h);omega,fun h=>by have x:=Finset.mem_range.mp (three h);omega⟩

private theorem coreFrame (a : Arena) (start w t : ℕ) (s d : NatState) (en : Enough a) (end_ : start+w ≤ a.limit)
    (frame : ∀j,¬NativeCompiledParseEdit.changed a start (start+w) j → d.mem j=s.mem j) (low : 128 ≤ t) (early : t < start) : d.mem t=s.mem t := by
  obtain ⟨reg1,reg2,reg3⟩:=boundedReg _ low
  have room:=facts en
  apply frame;unfold NativeCompiledParseEdit.changed touched base
  intro modif;rcases modif with (r1|active|plane|jobs)|r2|r3
  · exact reg1 r1
  · omega
  · omega
  · omega
  · exact reg2 r2
  · exact reg3 r3

private theorem freshHigh {mode a old done top words low} {s d : NatState} (high : highReady low old) (en : Enough a)
    (lower : low ≤ top) (cap_ : top+words ≤ a.limit) (inH : Healthy mode a top s.mem old) (outH : Healthy mode a (top+words) d.mem done)
    (frame : ∀j,¬NativeCompiledParseEdit.changed a top (top+words) j → d.mem j=s.mem j) : highReady low done := by
  intro p h;by_contra problem
  have extra:=facts en
  have pp : p<top := by omega
  have plim : p<a.limit := by omega
  have oldp : p∉old := fun pt=>problem (high p pt)
  have here : 128 ≤ base a.C p := by unfold base;omega
  obtain ⟨r1,r2,r3⟩:=boundedReg _ here
  have equal : d.mem (base a.C p)=s.mem (base a.C p) := by
    apply frame;unfold NativeCompiledParseEdit.changed touched
    have after : top+words ≤ base a.C p := by unfold base;omega
    have before : base a.C p < base a.C top := by unfold base;omega
    have jobs : base a.C p < a.jobs := by unfold base;omega
    intro modif;rcases modif with (r|source|plane|jobs_)|r|r
    · exact r1 r
    · omega
    · omega
    · omega
    · exact r2 r
    · exact r3 r
  have oldflag:=inH.2.1 p plim;have newflag:=outH.2.1 p plim
  simp [NativeCompanionSchedule.bit,h,oldp] at oldflag newflag
  omega

private theorem full (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (w : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (old : Finset ℕ) (s : NatState)
    (input : DirectoryParseRepair.Input mode a j H D top U q row x i n w side rs old s) :
    let x':=splice orderOps x i n (build w side rs)
    ∃ (cost words : ℕ) (d : NatState) (done : Finset ℕ),BEval a.R (DirectoryParseRepair.program mode) s cost d ∧ cost ≤ NativeCompiledParseEdit.duration a x i n w side rs+20 ∧
      words ≤ NativeCompiledParseEdit.allocated x i n w side rs ∧ old ⊆ done ∧ highReady (minSource D H) done ∧ d.input=s.input ∧ d.output=s.output ∧
      after j H D (top+words) {row with source:=d.mem 54,population:=(flatten x').length} d.mem ∧ NativeMeasuredSplice.Result mode a top words x' done d ∧
      (∀l < H,l≠j → ∀r,rowAt s.mem D l r → rowAt d.mem D l r) ∧
      ∀t,128 ≤ t → t≠passCell → t≠header+8 → t≠rowAddress D j → t≠rowAddress D j+1 → ¬NativeCompiledParseEdit.changed a top (top+words) t → d.mem t=s.mem t := by
  let x':=splice orderOps x i n (build w side rs)
  obtain ⟨t,d,time,ready,di,doo,agree,live⟩:=prep mode a j H D top U q row x i n w side rs old s input
  obtain ⟨c,words,z,done,run,cost,wlim,more,rep,zi,zo,frame⟩:=(native_compiled_parse_replacement mode a top q (sideBase U H row) x i n w side rs old).2.1 d live
  have cap_ : top+words ≤ a.limit := (Nat.add_le_add_left wlim _).trans input.capacity
  have high:=freshHigh input.oldHigh input.arena input.floor cap_ live.oldReady rep.2.2.2.1 frame
  have start:=input.floor;have room:=input.directory;have jh:=input.ordinal
  have min_ : minSource D H=D+5*H+32 := rfl
  have pre (p : ℕ) (big : 128 ≤ p) (low : p < top) : z.mem p=s.mem p := (coreFrame a top words p d z input.arena cap_ frame big low).trans (agree p big)
  obtain ⟨ctr,hh,dd,_,_,_,_,_,_,rowData⟩:=input.control
  have cz : z.mem passCell=j := (pre _ (by decide) (by change 142<top;omega)).trans ctr
  have hz : z.mem (header+5)=H := (pre _ (by decide) (by change 133<top;omega)).trans hh
  have dz : z.mem (header+4)=D := (pre _ (by decide) (by change 132<top;omega)).trans dd
  have rowZ : rowAt z.mem D j row := by intro l;have lh:=l.isLt;exact (pre _ (by unfold rowAddress;omega) (by unfold rowAddress;omega)).trans (rowData l)
  obtain ⟨v,pub,vi,vo,next,ret,final,kept⟩:=publishRow mode a j H D top words x' done z row input.arena cap_ jh room start high rep rowZ cz dz hz
  have complete : BEval a.R (DirectoryParseRepair.program mode) s (t+(c+7)) v := .seq ready (.seq run pub)
  refine ⟨t+(c+7),words,v,done,complete,by omega,wlim,more,high,vi.trans (zi.trans di),vo.trans (zo.trans doo),?_,final,?_,?_⟩
  · rwa [ret]
  · intro l lh distinct r startRow h
    have hi:=h.isLt
    have adr : 128 ≤ rowAddress D l+h := by unfold rowAddress;omega
    have old_ : rowAddress D l+h<top := by unfold rowAddress;omega
    have k1 : rowAddress D l+h≠rowAddress D j := by unfold rowAddress;omega
    have k2 : rowAddress D l+h≠rowAddress D j+1 := by unfold rowAddress;omega
    exact (kept _ (by omega) (by omega) (by unfold passCell rowAddress;omega) (by unfold header rowAddress;omega) k1 k2).trans ((pre _ adr old_).trans (startRow h))
  · intro p big ex0 ex1 ex2 ex3 safe
    exact (kept _ (by omega) (by omega) ex0 ex1 ex2 ex3).trans ((frame p safe).trans (agree p big))

private theorem joins (a b : List Entry) : lastKey (a++b)=orderOps.combine (lastKey a) (lastKey b) := by
  cases h : b.getLast? <;> simp [lastKey,orderOps,List.getLast?_append,h]
private abbrev seqOK := measured_sequence_splice Entry Measure orderOps lastKey (fun _ => rfl) joins
private theorem honest (e : Entry) : Sound orderOps (some (tip orderOps e)) := by rintro x h;obtain rfl:=Option.mem_some_iff.mp h;exact .leaf e
private theorem prependOK (e : Entry) (t : Table) (ok : Sound orderOps t) : Sound orderOps (NativeReplacementTree.prepend e t) ∧
    flatten (NativeReplacementTree.prepend e t)=e::flatten t := by
  obtain ⟨s,h⟩:=seqOK.1 t _ 0 0 ok (honest e)
  exact ⟨s,by simpa [NativeReplacementTree.prepend,flatten,tip,Tree.contents] using h⟩
private theorem cachedCount (x : Table) (ok : Sound orderOps x) : optCount x=(flatten x).length := by
  cases x with
  | none=>rfl
  | some t=>simpa [optCount,flatten] using (seqOK.2 t.height t (ok t (by simp))).2.2.1
private theorem buildOK (w : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) : Sound orderOps (build w side rs) ∧ flatten (build w side rs)=rs.map (entry w side) := by
  induction rs with
  | nil=>exact ⟨(by intro t h;cases h),rfl⟩
  | cons r rs ih=>obtain ⟨ok,flat⟩:=prependOK (entry w side r) _ ih.1;exact ⟨ok,flat.trans (congrArg (entry w side r :: ·) ih.2)⟩
private theorem expense (a : Arena) (H : ℕ) (x : Table) (i n : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row)
    (sound : Sound orderOps x) (stage : a.heightBound=H) (log_ : 2*Nat.log 2 (optCount x+rs.length+1) ≤ H) (patch : rs.length ≤ 2*H+1) :
    let L:=3*H+4
    NativeCompiledParseEdit.allocated x i n w side rs ≤ 2220*L^3 ∧ NativeCompiledParseEdit.duration a x i n w side rs+20 ≤ 190000*L^4 := by
  let L:=3*H+4;let m:=rs.length;let y:=build w side rs
  obtain ⟨ok,flat⟩:=buildOK w side rs
  have population : optCount y=m := by rw [cachedCount _ ok,flat,List.length_map]
  obtain ⟨fresh,steps⟩:=native_ordered_sequence_splice.2 x y i n sound ok
  rw [population] at fresh steps
  have L1 : 1 ≤ L := by dsimp [L];omega
  have mL : m ≤ L := by dsimp [m,L];omega
  have smallLog : NativeNumericBatch.logBound m ≤ L := by
    change Nat.log 2 (m+2)+1 ≤ L
    have bound:=Nat.log_le_self 2 (m+2);dsimp [m,L] at *;omega
  have fullLog : Nat.log 2 (optCount x+m+1)+1 ≤ L := by dsimp [m,L];omega
  have lm:=Nat.pow_le_pow_left smallLog 2;have lf:=Nat.pow_le_pow_left fullLog 2
  have pow1 : 1 ≤ L^3 := Nat.one_le_pow _ _ L1
  have h23 : L^2 ≤ L^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h34 : L^3 ≤ L^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL : L*L^3=L^4 := by ring
  have fm : wordsPerRow m*m ≤ 1120*L^3 := calc
    _ ≤ (1120*L^2)*L := Nat.mul_le_mul (Nat.mul_le_mul_left _ lm) mL
    _ = _ := by ring
  have tm : ticksPerRow m*m ≤ 1800*L^3 := calc
    _ ≤ (1800*L^2)*L := Nat.mul_le_mul (Nat.mul_le_mul_left _ lm) mL
    _ = _ := by ring
  have ff := fresh.trans (Nat.mul_le_mul_left 1100 lf);have tt:=steps.trans (Nat.mul_le_mul_left 1700 lf)
  let W:=wordsPerRow m*m+spliceWords x y i n
  have Wbest : W ≤ 2220*L^3 := by dsimp [W];omega
  have costLoop : (2*a.heightBound+1)*(11*W+4) ≤ 73272*L^4 := calc
    _ ≤ (3*L)*(24424*L^3) := Nat.mul_le_mul (by dsimp [L];omega) (by omega)
    _ = _ := by rw [←hL];ring
  change W ≤ 2220*L^3 ∧ ticksPerRow m*m+9+(spliceTicks x y i n+(2*a.heightBound+1)*(11*W+4)+48*W+18)+20 ≤ 190000*L^4
  exact ⟨Wbest,by omega⟩

private theorem transport (mode : Pass) (a : Arena) (j H D top words : ℕ) (row : PassRow) (x : Table) (old done : Finset ℕ) (s d d' : NatState)
    (data : DirectoryParseRepair.Output mode a j H D top words row x old done s d) (en : Enough a) (limit : minSource D H ≤ a.limit) (Dir : 160 ≤ D)
    (agree : ∀j,Outside 64 j → d'.mem j=d.mem j) (inp : d'.input=d.input) (out : d'.output=d.output) : DirectoryParseRepair.Output mode a j H D top words row x old done s d' := by
  obtain ⟨more,high,di,doo,after_,rep,all_,frame⟩:=data
  obtain ⟨pass,levels,dir,cursor,current⟩:=after_
  have large (l : ℕ) (p : Fin 5) : 128 ≤ rowAddress D l+p := by unfold rowAddress;omega
  have here:=agree 54 (Or.inl (by decide))
  refine ⟨more,high,inp.trans di,out.trans doo,⟨(agree _ (Or.inr (by decide))).trans pass,(agree _ (Or.inr (by decide))).trans levels,
    (agree _ (Or.inr (by decide))).trans dir,(agree _ (Or.inr (by decide))).trans cursor,?_⟩,
    committedResult x d d' rep (agree 6 (Or.inl (by decide))) here high en limit (fun k h=>agree _ (Or.inr (by unfold minSource at h;omega))),?_,?_⟩
  · intro l;rw [here];exact (agree _ (Or.inr (large _ _))).trans (current l)
  · intro l hl neq r source p;exact (agree _ (Or.inr (large _ _))).trans (all_ l hl neq r source p)
  · intro t bigger x y z u av;exact (agree _ (Or.inr bigger)).trans (frame t bigger x y z u av)

private theorem roomFor (mode : Pass) (a : Arena) (top q bitBase : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) : (DirectoryParseRepair.program mode).room := by
  have backend:=(native_compiled_parse_replacement mode a top q bitBase none 0 0 w side [] ∅).1
  refine ⟨?_,backend,?_⟩
  · norm_num [prepare,Cmd.room,setAll,args,Expr.need,slotExpr,loadWord]
  · norm_num [publish,countRoot,Cmd.room,Expr.need,slotExpr,loadWord]

theorem solution (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List NativeReplacementTree.Row) (old : Finset ℕ) :
    let x':=splice orderOps x i n (build width side rs);let code:=DirectoryParseRepair.program mode;let L:=3*H+4
    code.room ∧
    (∀s : NatState,DirectoryParseRepair.Input mode a j H D top U q row x i n width side rs old s → rs.length ≤ 2*H+1 →
      ∃ (cost words : ℕ) (d : NatState) (done : Finset ℕ),BEval a.R code s cost d ∧ cost ≤ 190000*L^4 ∧ words ≤ 2220*L^3 ∧
        DirectoryParseRepair.Output mode a j H D top words row x' old done s d) ∧
    (∀ (σ w : ℕ),a.R=cap σ → 8*(code.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc (code.emit.code pc) →
      DirectoryParseRepair.Input mode a j H D top U q row x i n width side rs old (FixedScaleController.observe c) → rs.length ≤ 2*H+1 →
      ∃ (steps words : ℕ) (done : Finset ℕ),steps ≤ (code.emit.size+2)*(190000*L^4) ∧ words ≤ 2220*L^3 ∧
        let d:=run P ω c steps;d.pc=pc+code.emit.size ∧ DirectoryParseRepair.Output mode a j H D top words row x' old done (FixedScaleController.observe c) (FixedScaleController.observe d) ∧
        (∀l<steps,¬IsCompleted P (run P ω c l)) ∧ ∀ l ≤ steps,(run P ω c l).coinPos=c.coinPos ∧ usedCells (run P ω c l) ≤ usedCells c+l) ∧
    (∀ (op : FragmentPass) (dec : ℕ→ParseSymbol),let measures:=MeasuredParseEndpoints.ops op;let label:=fun v : Entry=>dec v.2
      MeasuredSequenceRelabelling.seq measures label x'=splice measures (MeasuredSequenceRelabelling.seq measures label x) i n (LocalParseSplice.fromList op (rs.map (fun r=>dec r.2)))) := by
  let x':=splice orderOps x i n (build width side rs)
  let code:=DirectoryParseRepair.program mode
  have room_ : code.room := roomFor mode a top q 0 width side
  have abstract_ (s : NatState) (arg : DirectoryParseRepair.Input mode a j H D top U q row x i n width side rs old s) (patch : rs.length ≤ 2*H+1) :
      ∃ (cost words : ℕ) (d : NatState) (done : Finset ℕ),BEval a.R code s cost d ∧ cost ≤ 190000*(3*H+4)^4 ∧ words ≤ 2220*(3*H+4)^3 ∧
        DirectoryParseRepair.Output mode a j H D top words row x' old done s d := by
    obtain ⟨cost,words,d,done,run_,tm,space,rest⟩:=full mode a j H D top U q row x i n width side rs old s arg
    have Hlim : 2*Nat.log 2 (optCount x+rs.length+1) ≤ H := arg.height.trans_eq arg.heightBudget.symm
    have bounds:=expense a H x i n width side rs arg.sound arg.heightBudget.symm Hlim patch
    exact ⟨cost,words,d,done,run_,tm.trans bounds.2,space.trans bounds.1,rest⟩
  refine ⟨room_,abstract_,?_,(native_compiled_parse_replacement mode a top q (sideBase U H row) x i n width side rs old).2.2.2⟩
  intro σ w aR good P ω pc c pc_ code_ args patch
  let s:=FixedScaleController.observe c
  obtain ⟨k,words,d,done,run_,time,space,out⟩:=abstract_ s args patch
  rw [aR] at run_
  obtain ⟨n,num,pc1,match_,middle,limit⟩:=native_command_link code room_ σ w good s d k run_ P ω pc c pc_ code_ ⟨fun _ _=>rfl,rfl,rfl⟩
  have cap_ : minSource D H ≤ a.limit := args.floor.trans ((Nat.le_add_right ..).trans args.capacity)
  exact ⟨n,words,done,num.trans (Nat.mul_le_mul_left _ time),space,pc1,transport mode a j H D top words row x' old done s d _ out args.arena cap_ args.directory match_.mem match_.input match_.output,fun l hl=>(middle l hl).2.2,limit⟩
