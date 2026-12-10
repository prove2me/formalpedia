-- Prove2me | solution 1 for DynApproxIdx.Main.native_fixed_scale_dual_fringe_buffers
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T10:36:15.213818+00:00
-- url     : https://prove2.me/submissions/134449b9-166b-4ff5-af27-d887922713a0

import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_44.hex_bd.Thm_DynApproxIdx_Main_native_parse_info_companion
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes
import Theorems.hex_cf.hex_16.Thm_DynApproxIdx_Main_native_edit_fringe_records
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
private theorem bindStore {R i v : ℕ} {a e : Expr} {s : NatState} (addr : Value R s.mem a i) (ext : Outside 64 i) (value : Value R s.mem e v) :
    BEval R (.store a e) s 1 (s.put i v) := by
  have consider : BEval R (.store a e) s 1 (s.put (a.eval s.mem) (e.eval s.mem)) := .store addr.1 (addr.2 ▸ ext) value.1
  rwa [addr.2,value.2] at consider
open DynApproxIdx.Main.DualPatchFringes DynApproxIdx.Main.NativeEditFringes DynApproxIdx.Main.NativeRunBoundaries
private theorem sourceLen (w : ℕ→ℕ) (f : ℕ→Bool) (xs : List ℕ) :
    (source w f xs).length=3*xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [source,List.flatMap_cons,NativeNumericFormation.triple] at ih ⊢;omega

private theorem edgeLen (a : Edge) : a.toList.length ≤ 1 := by cases a <;> simp
private theorem oneLen (a : Edge) : (one a).length=a.toList.length := by simp [one]

private theorem surrounding (R mid len dst ix wb sb : ℕ) (xs : List ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (a b : Edge) (s : NatState)
    (midOK : 128 ≤ mid ∧ mid<R) (lenOK : 128 ≤ len ∧ len<R) (dstOK : 128 ≤ dst ∧ dst+1 < ix-3)
    (c0 : s.mem mid=ix) (c1 : s.mem len=xs.length) (band : Band R ix xs) (tablesOK : 128 ≤ wb ∧ wb<R ∧ 128 ≤ sb ∧ sb<R)
    (inputs : s.mem 48=tag a ∧ s.mem 49=tag b ∧ s.mem 51=wb ∧ s.mem 52=sb)
    (words : wordsAt s.mem ix (source w side xs)) (edges : edgeCells R wb sb ix xs.length w side s a b) :
    ∃ k d,k ≤ 20 ∧ BEval R (oneSide mid len dst) s k d ∧ d.input=s.input ∧ d.output=s.output ∧
      span d.mem dst ix w side a b xs ∧
      ∀j,j∉fringeRegs → j≠dst → j≠dst+1 → ¬active ix xs.length j → d.mem j=s.mem j := by
  obtain ⟨floor,cap⟩:=band
  obtain ⟨wm,wR,sm,sR⟩:=tablesOK
  obtain ⟨ta,tb,wbase,sbase⟩:=inputs
  let t:=s.put 58 ix
  let u:=t.put 57 (ix+3*xs.length)
  have read:=addrWord (s:=s) (d:=s) (fun _ _=>rfl) midOK.1 midOK.2 c0 (by omega : ix<R)
  have first : BEval R (.set 58 (loadWord mid)) s 1 t := putSet read.1 read.2
  have tbase : t.mem 58=ix := by simp [t,NatState.put]
  have readN:=addrWord (s:=s) (d:=t) (fun j hj=>keep _ _ _ _ (by omega)) lenOK.1 lenOK.2 c1 (by omega : xs.length<R)
  have add:=plusVal (vreg t.mem 58 ix (by decide) (by omega) tbase) (multVal (litVal _ 3 (by omega)) readN)
  have next : BEval R (.set 57 (reg 58+3*loadWord len)) t 1 u := putSet add.1 add.2
  have frame (j : ℕ) (ne : j≠57) (ne' : j≠58) : u.mem j=s.mem j :=
    (keep t 57 _ j ne).trans (keep s 58 _ j ne')
  have high (j : ℕ) (h : 128 ≤ j) : u.mem j=s.mem j := frame j (by omega) (by omega)
  have emitted:=native_edit_fringe_records.2.1.1 R ix wb sb w side a b xs u floor cap wm wR sm sR
    ((frame _ (by decide) (by decide)).trans ta) ((frame _ (by decide) (by decide)).trans tb)
    ((frame _ (by decide) (by decide)).trans wbase) ((frame _ (by decide) (by decide)).trans sbase)
    (by simp [u,t,NatState.put]) (by simp [u,NatState.put]) (fun i hi=>(high _ (by omega)).trans (words i hi))
    (by
      intro id h
      obtain ⟨idok,wok,wup,sup,wclear,sclear,wv,sv⟩:=edges id h
      unfold active at wclear sclear
      exact ⟨idok,wok,wup,sup,by unfold clean;omega,by unfold clean;omega,(high _ (by omega)).trans wv,(high _ (by omega)).trans sv⟩)
  obtain ⟨k,v,kfit,ev,vi,vo,left,right,packed,vframe⟩:=emitted
  let low:=ix-3*a.toList.length
  let last:=ix+3*xs.length+3*b.toList.length
  let out:=v.put dst low
  let final:=out.put (dst+1) last
  have ab:=edgeLen a
  have bb:=edgeLen b
  have lo : low<R := by dsimp [low];omega
  have endok : last<R := by dsimp [last];omega
  have st1 : BEval R (.store (.lit dst) (reg 58)) v 1 out :=
    bindStore (litVal _ _ (by omega)) (Or.inr dstOK.1) (vreg _ _ _ (by decide) lo left)
  have after57 : out.mem 57=last := (keep v dst low 57 (by omega)).trans right
  have st2 : BEval R (.store (.lit (dst+1)) (reg 57)) out 1 final :=
    bindStore (litVal _ _ (by omega)) (Or.inr (by omega)) (vreg _ _ _ (by decide) endok after57)
  have preserved (j : ℕ) (ne : j≠dst+1) (nd : j≠dst) : final.mem j=v.mem j :=
    (keep out (dst+1) last j ne).trans (keep v dst low j nd)
  refine ⟨_,final,by omega,.seq first (.seq next (.seq ev (.seq st1 st2))),vi,vo,⟨?_,?_,?_⟩,?_⟩
  · simp [final,out,NatState.put,low]
  · simp [final,NatState.put,last]
  · rw [←left]
    intro i hi
    rw [preserved _ (by omega) (by omega)]
    exact packed i hi
  · intro j hn nd ne clear
    have nf : j≠57 ∧ j≠58 := by constructor <;> intro eq <;> subst j <;> exact hn (by decide)
    unfold active at clear
    rw [preserved _ ne nd,vframe j hn (by omega) (by omega),frame j nf.1 nf.2]

namespace ReadyContext
open DynApproxIdx.Main DynApproxIdx.Main.PreparedParseContexts DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.MeasuredAnchorRAMLookup (weight Axis)
open DynApproxIdx.Main.MeasuredSpliceCompanion (weighted)
open DynApproxIdx.Main.NativeCompanionReplay (summary)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
private theorem facts {a : Arena} (ok : Enough a) :
    a.B<a.R ∧ 128 ≤ a.limit ∧ a.limit ≤ a.C ∧ a.C+32*a.limit+32 ≤ a.jobs ∧ a.jobs+a.limit+1<a.R ∧ a.heightBound+1<a.R := ok
private theorem header {B R hi m p} (t : Bin) (s : placed B R hi m p t) :
    128 ≤ p ∧ p+13 ≤ hi ∧ (∀ j : Fin 13,m (p+j)=(t.fields (m (p+5)) (m (p+6)))[j.val]!) := by
  cases t <;> exact ⟨s.1,s.2.1,s.2.2.1⟩
private theorem keys_unique {x y : OrderedNameTable.Key} (h : NativeOrderedLookup.parts x=NativeOrderedLookup.parts y) : x=y := by
  cases x <;> cases y <;> simp_all [NativeOrderedLookup.parts]
private theorem unique_shape {B R hi m p} (t : Bin) (s : SignatureArena.placed B R hi m p t) :
    ∀u,SignatureArena.placed B R hi m p u → t=u := by
  induction t generalizing p with
  | tip k id=>
    intro u found;have row:=(header _ s).2.2
    cases u with
    | tip key n=>
      have other:=(header _ found).2.2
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
    | fork ar a b=>have x : m p=0 :=row 0;have y : m p=1 :=(header _ found).2.2 0;omega
  | fork ar a b ia ib=>
    intro u found;have row:=(header _ s).2.2
    cases u with
    | tip k n=>have x : m p=1 :=row 0;have y : m p=0 :=(header _ found).2.2 0;omega
    | fork n x y=>
      have l:=ia s.2.2.2.1 x found.2.2.2.1
      have r:=ib s.2.2.2.2 y found.2.2.2.2
      have e : m (p+7)=ar := row 7;have f : m (p+7)=n :=(header _ found).2.2 7
      rw [l,r,e.symm.trans f]


private theorem sizes (dec : ℕ→ParseSymbol) (t : Bin) :
    (word dec t).length=size t ∧ size t=weight .rows (weighted t) ∧ word dec t≠[] := by
  induction t with
  | tip=>simp [word,size,weighted,weight]
  | fork deg a b ia ib=>simp [word,size,weighted,weight,ia,ib]

private theorem decoder_names (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    ∀z∈word dec t,dec (name z)=z := by
  induction t with
  | tip k id=>intro s hs;have eq : s=dec id := List.mem_singleton.mp hs;subst s;rw [good.1]
  | fork deg a b ia ib=>
    intro z h;rcases List.mem_append.mp h with l|r
    · exact ia good.1 z l
    · exact ib good.2 z r
private theorem injNames (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    ∀z∈word dec t,∀v∈word dec t,name z=name v → z=v := by
  intro z hz v hv eq;have inv:=decoder_names op dec name t good
  exact (inv z hz).symm.trans ((congrArg dec eq).trans (inv v hv))

private theorem actualSummary (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (t : Bin) (good : faithful op dec name t) :
    summary (NativeParseInfo.kind op) t=numeric op name (word dec t) := by
  induction t with
  | tip k id=>
    obtain ⟨nm,raw,flag⟩:=good
    rw [summary,word,raw,flag];simpa only [nm,numeric] using native_parse_info_companion.2.1 op name (dec id)
  | fork ar a b ia ib=>
    rw [summary,word,ia good.1,ib good.2]
    exact native_parse_info_companion.2.2 op name (word dec a) (word dec b) (sizes dec a).2.2 (sizes dec b).2.2
      (injNames op dec name (.fork ar a b) good)

private theorem fullBudget (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) {B R top m p} (t : Bin)
    (heap : placed B R top m p t) (good : faithful op dec name t) (pop : weight .rows (weighted t)<R) (letters : weight .letters (weighted t)<R) :
    Budget R name (word dec t) := by
  refine ⟨(sizes dec t).1.trans_lt ((sizes dec t).2.1.trans_lt pop),?_,?_,injNames op dec name t good⟩
  · have eq : (fragmentSpelling (word dec t)).length=weight .letters (weighted t) := by
      clear heap pop letters
      induction t with
      | tip k id=>simpa [word,fragmentSpelling,weight,weighted,MeasuredAnchorRAMLookup.rowPayload] using good.2.1.symm
      | fork ar a b ia ib=>simp [word,fragmentSpelling,List.flatMap_append,weighted,weight,←ia good.1,←ib good.2]
    exact eq.trans_lt letters
  · clear pop letters
    induction t generalizing p with
    | tip k id=>
      intro z mem;have eq : z=dec id := List.mem_singleton.mp mem;subst z;rw [good.1];exact heap.2.2.2.2
    | fork ar a b ia ib=>
      intro z hz;rcases List.mem_append.mp hz with l|r
      · exact ia heap.2.2.2.1 good.1 z l
      · exact ib heap.2.2.2.2 good.2 z r

private theorem tree_ready (op : FragmentPass) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (a : Arena) (top q : ℕ)
    (m : ℕ→ℕ) (done : Finset ℕ) (en : Enough a) (cap : top ≤ a.limit) (after : MeasuredSpliceCompanion.base a.C a.limit+32 ≤ q)
    (store : Healthy (NativeParseInfo.kind op) a top m done) (p : ℕ) (t : Bin) (heap : placed a.B a.R top m p t)
    (good : faithful op dec name t) (ready : p∈done) (pop : weight .rows (weighted t)<a.R)
    (current : ℕ→ℕ) (agree : ∀j,128 ≤ j → current j=m j) :
    treeAt a.R a.C q (fun z=>numeric op name (word dec z)) current p t := by
  have H:=facts en
  obtain ⟨known,placedK,record,child⟩:=store.1 p ready
  obtain rfl:=unique_shape t heap known placedK
  have P:=header t heap
  have own : NativeParseInfo.stored current (NativeContextRead.base a.C p) (numeric op name (word dec t)) := by
    rw [←actualSummary op dec name t good]
    intro j hj;exact (agree _ (by unfold NativeContextRead.base;omega)).trans (record.2 j hj)
  have sizeCount : (numeric op name (word dec t)).count=size t := by exact (sizes dec t).1
  have addresses : p+7 ≤ q ∧ 128 ≤ NativeContextRead.base a.C p ∧ NativeContextRead.base a.C p+19 ≤ q := by
    unfold MeasuredSpliceCompanion.base at after;unfold NativeContextRead.base;omega
  cases t with
  | tip k id=>exact ⟨P.1,addresses.1,addresses.2.1,addresses.2.2,own,sizeCount,(sizes dec _).2.1.trans_lt pop,trivial⟩
  | fork deg l r=>
    refine ⟨P.1,addresses.1,addresses.2.1,addresses.2.2,own,sizeCount,(sizes dec _).2.1.trans_lt pop,?_⟩
    have hL:=header _ heap
    change treeAt _ _ _ _ current (current (p+5)) _ ∧ treeAt _ _ _ _ current (current (p+6)) _
    rw [agree _ (by omega),agree _ (by omega)]
    change weight .rows (weighted l)+weight .rows (weighted r)<a.R at pop
    exact ⟨tree_ready op dec name a top q m done en cap after store _ l heap.2.2.2.1 good.1 child.1 (by omega) current agree,
      tree_ready op dec name a top q m done en cap after store _ r heap.2.2.2.2 good.2 child.2 (by omega) current agree⟩
termination_by t

private theorem weights_fit {R p : ℕ} {m : ℕ→ℕ} (t : MeasuredAnchorRAMLookup.Tree) (repr : MeasuredAnchorRAMLookup.stored R m p t) :
    ∀ axis,weight axis t<R := by cases t <;> exact fun d=>(repr.1.2.2 d).2


private theorem inputs (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow) (x : Table)
    (done : Finset ℕ) (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (i bo bn : ℕ) (before after : List ℕ)
    (w : ℕ→ℕ) (side : ℕ→Bool) (s u : NatState)
    (h : DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after w side s) (ag : Same s u) :
    planeAt a.R a.C (DualPatchFringes.scratch U+16) op dec name u.mem (s.mem (rowAddress D j)) (form x) ∧
    Budget a.R name (sequence dec (form x)) := by
  have en:=facts h.arena
  have heap:=h.dictionary;have ready:=h.ready;have look:=h.measured;have valid:=h.faithful
  cases x with
  | none=>
    refine ⟨heap,?_⟩
    change Budget a.R name []
    exact ⟨by simpa using (by omega : 0 < a.R),by simpa [fragmentSpelling] using (by omega : 0 < a.R),by simp,by simp [Set.InjOn]⟩
  | some t=>
    have gd:=valid t (by simp)
    have count:=weights_fit _ look.1 Axis.rows
    have length:=weights_fit _ look.1 Axis.letters
    exact ⟨tree_ready op dec name a top _ s.mem done h.arena h.sourceCapacity h.planeGap h.tree _ _ heap gd ready count u.mem ag,
      fullBudget op dec name _ heap gd count length⟩
end ReadyContext
section
variable {op : FragmentPass} {a : Arena} {D j H top U : ℕ} {row : PassRow} {x : Table} {done : Finset ℕ}
    {dec : ℕ→ParseSymbol} {name : ParseSymbol→ℕ} {i bo bn : ℕ} {before after : List ℕ} {w : ℕ→ℕ} {side : ℕ→Bool} {s : NatState}
private theorem ctx (h : DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after w side s) :
    ∃ k d,k ≤ 96*(levels (form x)+1)+37 ∧ BEval a.R (.seq contextArgs (NativeEditFringes.program (NativeParseInfo.kind op))) s k d ∧
      d.input=s.input ∧ d.output=s.output ∧
      Record op name ((sequence dec (form x)).take i) ((sequence dec (form x)).drop (i+before.length)) d ∧
      ∀z,128 ≤ z → (z < DualPatchFringes.scratch U+26 ∨ DualPatchFringes.scratch U+35 ≤ z) →
        (z < DualPatchFringes.scratch U+58 ∨ DualPatchFringes.scratch U+67 ≤ z) → d.mem z=s.mem z := by
  obtain ⟨dir,height,limit,pass,cut,amount,count,oldBase,newBase,rowData⟩:=h.control
  let ptr:=rowAddress D j
  have en:=ReadyContext.facts h.arena
  have flo:=h.sourceFloor;have cap:=h.sourceCapacity;have lev:=h.ordinal;have dirlo:=h.directory
  have ext:=h.extent;have lim:=h.heapLimit;have hei:=h.height;have ci:=h.levelFit;have cn:=h.oldFit
  have ptrlo : 128 ≤ ptr := by unfold ptr rowAddress;omega
  have ptrup : ptr+5 ≤ top := by unfold ptr rowAddress;unfold minSource at flo;omega
  have uf : U<a.R := by unfold DualPatchFringes.scratch at ext;omega
  have src : s.mem ptr=row.source := rowData 0
  have cm : s.mem (ptr+4)=row.companion := rowData 4
  have cf : row.companion=a.C := h.plane
  have rootFit : row.source < a.R := by
    have heap:=h.dictionary
    cases x with
    | none=>change s.mem ptr=0 at heap;omega
    | some t=>have B:=ReadyContext.header _ heap;change 128 ≤ s.mem ptr ∧ s.mem ptr+13 ≤ top ∧ _ at B;omega
  have inode : ∀{d : NatState},Same s d → Value a.R d.mem slotExpr ptr := by
    intro d ag;exact plusVal (addrWord ag (by decide) (by change 132<a.R;omega) dir (by unfold minSource at flo;omega))
      (multVal (litVal _ 5 (by omega)) (addrWord ag (by decide) (by change 142<a.R;omega) pass (by omega)))
  have sc {d : NatState} (ag : Same s d) : Value a.R d.mem scratchExpr (DualPatchFringes.scratch U) :=
    multVal (litVal _ 69 (by omega)) (addrWord ag (by decide) (by change 135<a.R;omega) limit uf)
  have S0 : Same s s := fun _ _=>rfl
  let y1:=s.put 63 (ptr)
  have E1 : Value a.R s.mem (slotExpr) (ptr) := inode S0
  have M1 : BEval a.R (.set 63 (slotExpr)) s 1 y1 := putSet E1.1 E1.2
  have S1 : Same s y1 := nextSame S0 _ _ (by decide)
  let y2:=y1.put 36 (a.C)
  have E2 : Value a.R y1.mem (.load (reg 63+4)) (a.C) := atSlot (off:=4) S1 (by simp [y1,NatState.put]) ptrlo (by omega) (cm.trans cf) (by omega)
  have M2 : BEval a.R (.set 36 (.load (reg 63+4))) y1 1 y2 := putSet E2.1 E2.2
  have S2 : Same s y2 := nextSame S1 _ _ (by decide)
  let y3:=y2.put 37 (DualPatchFringes.scratch U+16)
  have E3 : Value a.R y2.mem (scratchExpr+16) (DualPatchFringes.scratch U+16) := plusVal (sc S2) (litVal _ 16 (by omega))
  have M3 : BEval a.R (.set 37 (scratchExpr+16)) y2 1 y3 := putSet E3.1 E3.2
  have S3 : Same s y3 := nextSame S2 _ _ (by decide)
  let y4:=y3.put 38 (row.source)
  have E4 : Value a.R y3.mem (.load (reg 63)) (row.source) := atSlot0 S3 (by simp [y3,y2,y1,NatState.put]) ptrlo (by omega) src rootFit
  have M4 : BEval a.R (.set 38 (.load (reg 63))) y3 1 y4 := putSet E4.1 E4.2
  have S4 : Same s y4 := nextSame S3 _ _ (by decide)
  let y5:=y4.put 39 (i)
  have E5 : Value a.R y4.mem (loadWord cutCell) (i) := addrWord S4 (by decide) (by change 145<a.R;omega) cut ci
  have M5 : BEval a.R (.set 39 (loadWord cutCell)) y4 1 y5 := putSet E5.1 E5.2
  have S5 : Same s y5 := nextSame S4 _ _ (by decide)
  let y6:=y5.put 46 (DualPatchFringes.scratch U+48)
  have E6 : Value a.R y5.mem (scratchExpr+48) (DualPatchFringes.scratch U+48) := plusVal (sc S5) (litVal _ 48 (by omega))
  have M6 : BEval a.R (.set 46 (scratchExpr+48)) y5 1 y6 := putSet E6.1 E6.2
  have S6 : Same s y6 := nextSame S5 _ _ (by decide)
  let y7:=y6.put 47 (before.length)
  have E7 : Value a.R y6.mem (loadWord removeCell) (before.length) := addrWord S6 (by decide) (by change 146<a.R;omega) amount cn
  have M7 : BEval a.R (.set 47 (loadWord removeCell)) y6 1 y7 := putSet E7.1 E7.2
  have S7 : Same s y7 := nextSame S6 _ _ (by decide)
  have init : BEval a.R contextArgs s 7 y7 := .seq M1 (.seq M2 (.seq M3 (.seq M4 (.seq M5 (.seq M6 (.seq M7 (.skip _)))))))
  have native:=ReadyContext.inputs op a D j H top U row x done dec name i bo bn before after w side s y7 h S7
  have execute:=native_edit_fringe_records.1.1 op a.R a.C (DualPatchFringes.scratch U+16) (DualPatchFringes.scratch U+48) (s.mem ptr) i before.length dec name (form x) y7
    (by unfold DualPatchFringes.scratch;omega) (by omega) (by omega) ci cn
    (by simp [y7,y6,y5,y4,y3,y2,y1,NatState.put]) (by simp [y7,y6,y5,y4,y3,NatState.put])
    (by simp [y7,y6,y5,y4,NatState.put,src]) (by simp [y7,y6,y5,NatState.put])
    (by simp [y7,y6,NatState.put]) (by simp [y7,NatState.put]) native.1 native.2
  obtain ⟨k,d,bound,ev,di,doo,record,frame⟩:=execute
  refine ⟨_,d,by omega,.seq init ev,di,doo,record,?_⟩
  intro z hz hq hu
  have small : ∀j∈NativeEditFringes.regs,j<64 := by decide
  exact (frame z (fun mem=>by have := small z mem;omega) (by omega) (by omega)).trans (S7 z hz)
private theorem setPlanes (R U D j H : ℕ) (row : PassRow) (s : NatState)
    (bounds : 160 ≤ D ∧ rowAddress D j+5 ≤ U ∧ 128 ≤ U ∧ H<R ∧ DualPatchFringes.scratch U+67<R ∧ sideBase U H row<R)
    (mem : s.mem (header+4)=D ∧ s.mem (header+5)=H ∧ s.mem (header+7)=U ∧ s.mem passCell=j ∧ rowAt s.mem D j row) :
    ∃ k d,k ≤ 5 ∧ BEval R tables s k d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 51=widths U ∧ d.mem 52=sideBase U H row ∧ ∀ z,z≠40 → z≠51 → z≠52 → d.mem z=s.mem z := by
  obtain ⟨floor,extent,inf,hh,size,sideOK⟩:=bounds
  obtain ⟨cd,ch,cu,cj,rd⟩:=mem
  unfold DualPatchFringes.scratch at size
  let ptr:=rowAddress D j
  have lower : 128 ≤ ptr := by unfold ptr rowAddress;omega
  have pl : ptr+5 ≤ U := extent
  have jj : j<R := by unfold rowAddress at extent;omega
  have dd : D<R := by unfold rowAddress at extent;omega
  have oldside : row.side<R := by by_cases z : row.side=0;omega;simpa [sideBase,z] using sideOK
  have rside : s.mem (ptr+3)=row.side := rd 3
  have S0 : Same s s := fun _ _=>rfl
  let y1:=s.put 40 ptr
  have addr : Value R s.mem slotExpr ptr := plusVal (addrWord S0 (by decide) (by change 132<R;omega) cd dd)
    (multVal (litVal _ 5 (by omega)) (addrWord S0 (by decide) (by change 142<R;omega) cj jj))
  have M1 : BEval R (.set 40 slotExpr) s 1 y1 := putSet addr.1 addr.2
  have S1 := nextSame S0 40 ptr (by decide)
  let y2:=y1.put 51 (widths U)
  have wf : Value R y1.mem (68*loadWord (header+7)) (widths U) := multVal (litVal _ 68 (by omega)) (addrWord S1 (by decide) (by change 135<R;omega) cu (by omega))
  have M2 : BEval R (.set 51 (68*loadWord (header+7))) y1 1 y2 := putSet wf.1 wf.2
  have S2 := nextSame S1 51 (widths U) (by decide)
  let y3:=y2.put 52 row.side
  have bp : y2.mem 40=ptr := by simp [y2,y1,NatState.put]
  have subaddr:=plusVal (vreg y2.mem 40 ptr (by decide) (by omega : ptr<R) bp) (litVal _ 3 (by omega))
  have cell : y2.mem ((reg 40+3).eval y2.mem)=row.side := by change y2.mem (y2.mem 40+3)=_;rw [bp,S2 _ (by omega),rside]
  have sd : Value R y2.mem (.load (reg 40+3)) row.side := ⟨⟨subaddr.1,Or.inr (by change 128 ≤ y2.mem 40+3;omega),cell.trans_lt oldside⟩,cell⟩
  have M3 : BEval R (.set 52 (.load (reg 40+3))) y2 1 y3 := putSet sd.1 sd.2
  have init : BEval R (setAll [(40,slotExpr),(51,68*loadWord (header+7)),(52,.load (reg 40+3))]) s 3 y3 :=
    .seq M1 (.seq M2 (.seq M3 (.skip _)))
  have S3:=nextSame S2 52 row.side (by decide)
  have base : y3.mem 52=row.side := by simp [y3,NatState.put]
  have ww : y3.mem 51=widths U := by simp [y3,y2,NatState.put]
  have frame (z : ℕ) (h0 : z≠40) (h1 : z≠51) (h2 : z≠52) : y3.mem z=s.mem z :=
    (keep _ _ _ _ h2).trans ((keep _ _ _ _ h1).trans (keep _ _ _ _ h0))
  have test : (reg 52).small R y3.mem ∧ (1:Expr).small R y3.mem := ⟨regFit (by decide) (base.trans_lt oldside),by change 1<R;omega⟩
  by_cases z : row.side=0
  · have wr : Value R y3.mem ((71+loadWord (header+5))*loadWord (header+7)) (sideBase U H row) := by
      rw [sideBase,if_pos z];exact multVal (plusVal (litVal _ 71 (by omega)) (addrWord S3 (by decide) (by change 133<R;omega) ch hh))
        (addrWord S3 (by decide) (by change 135<R;omega) cu (by omega))
    exact ⟨_,_,by decide,.seq init (.yes test (by change y3.mem 52<1;omega) (putSet wr.1 wr.2)),rfl,rfl,
      (keep _ _ _ _ (by decide)).trans ww,by simp [NatState.put],fun j a b c=>(keep _ _ _ _ c).trans (frame j a b c)⟩
  · exact ⟨_,_,by decide,.seq init (.no test (by change 1 ≤ y3.mem 52;omega) (.skip _)),rfl,rfl,ww,by simpa [sideBase,z] using base,frame⟩

private theorem transferEdges {R wb sb ix : ℕ} {w : ℕ→ℕ} {side : ℕ→Bool} {s d : NatState} {a b : Edge} {m : ℕ}
    (h : edgeCells R wb sb ix m w side s a b)
    (same : ∀id∈one a++one b,d.mem (wb+id)=s.mem (wb+id) ∧ d.mem (sb+id)=s.mem (sb+id)) :
    edgeCells R wb sb ix m w side d a b := by
  intro id hmem
  obtain ⟨i0,i1,i2,i3,i4,i5,v,v'⟩:=h id hmem
  exact ⟨i0,i1,i2,i3,i4,i5,(same id hmem).1.trans v,(same id hmem).2.trans v'⟩

private theorem bandWords {w : ℕ→ℕ} {side : ℕ→Bool} {s d : NatState} {ix : ℕ} {xs : List ℕ}
    (h : wordsAt s.mem ix (source w side xs)) (same : ∀z,active ix xs.length z → d.mem z=s.mem z) :
    wordsAt d.mem ix (source w side xs) := by
  intro i hi;rw [sourceLen] at hi
  exact (same _ (by unfold active;omega)).trans (h i (by rwa [sourceLen]))

private theorem spanFrame {w : ℕ→ℕ} {side : ℕ→Bool} {s d : NatState} {dst ix : ℕ} {xs : List ℕ} {a b : Edge}
    (band : 131 ≤ ix) (h : span s.mem dst ix w side a b xs)
    (same : ∀z,z=dst ∨ z=dst+1 ∨ active ix xs.length z → d.mem z=s.mem z) : span d.mem dst ix w side a b xs := by
  refine ⟨(same _ (.inl rfl)).trans h.1,(same _ (.inr (.inl rfl))).trans h.2.1,?_⟩
  intro j hj
  have ha:=edgeLen a;have hb:=edgeLen b
  rw [sourceLen,narrow,List.length_append,List.length_append,oneLen,oneLen] at hj
  exact (same _ (.inr (.inr (by unfold active;omega)))).trans (h.2.2 _ (by rwa [sourceLen,narrow,List.length_append,List.length_append,oneLen,oneLen]))

private theorem full (h : DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after w side s) :
    ∃ k d,k ≤ 96*(levels (form x)+1)+82 ∧ BEval a.R (DualPatchFringes.program (NativeParseInfo.kind op)) s k d ∧
      DualPatchFringes.Output op U i bo bn x dec name before after w side s d := by
  let pre:=(sequence dec (form x)).take i
  let suf:=(sequence dec (form x)).drop (i+before.length)
  let l:=NativeEditFringes.left op name pre
  let r:=NativeEditFringes.right op name suf
  let q:=DualPatchFringes.scratch U
  have en:=ReadyContext.facts h.arena;have heap:=h.heapLimit;have height:=h.height;have floor:=h.sourceFloor;have topOK:=h.sourceCapacity
  have pos:=h.ordinal;have dirlo:=h.directory;have qfit:=h.extent;have oldBeyond:=h.oldBeyond;have newBeyond:=h.newBeyond
  have ob:=h.oldWindow;have nb:=h.newWindow; have bitFit:=h.upperBits;have bitlo:=h.bottomBits
  have ul : 128 ≤ U := by omega
  have qlo : U+160 ≤ q := by unfold q DualPatchFringes.scratch;omega
  have fit : q+67 < a.R := qfit
  have boH : q+67 ≤ bo-3 := oldBeyond
  have bnH : q+67 ≤ bn-3 := newBeyond
  have sl : q+67 ≤ sideBase U H row := bitlo
  have wb : 128 ≤ widths U ∧ widths U < q := by unfold widths q DualPatchFringes.scratch;omega
  have tablesOK : 128 ≤ widths U ∧ widths U < a.R ∧ 128 ≤ sideBase U H row ∧ sideBase U H row < a.R := by omega
  have ptrfit : rowAddress D j+5 ≤ U := by unfold rowAddress;unfold minSource at floor;omega
  obtain ⟨nk,v,kv,ev,vi,vo,rect,frameV⟩:=ctx h
  have vlow (z : ℕ) (hz : 128 ≤ z) (up : z<q) : v.mem z=s.mem z := frameV _ hz (Or.inl (by change z<q+26;omega)) (Or.inl (by change z<q+58;omega))
  obtain ⟨cd,ch,cu,cj,ci,cm,cn,cbo,cbn,rd⟩:=h.control
  have rv : rowAt v.mem D j row := by
    intro k;have sz:=k.isLt
    exact (vlow _ (by unfold rowAddress;omega) (by omega)).trans (rd k)
  obtain ⟨mk,u,ku,eu,ui,uo,uw,us,frU⟩:=setPlanes a.R U D j H row v ⟨dirlo,ptrfit,ul,by omega,qfit,bitFit⟩
    ⟨(vlow _ (by decide) (by change 132<q;omega)).trans cd,(vlow _ (by decide) (by change 133<q;omega)).trans ch,
      (vlow _ (by decide) (by change 135<q;omega)).trans cu,(vlow _ (by decide) (by change 142<q;omega)).trans cj,rv⟩
  have frame (z : ℕ) (hz : 128 ≤ z) (gap : z<q ∨ q+67 ≤ z) : u.mem z=s.mem z :=
    (frU z (by omega) (by omega) (by omega)).trans (frameV _ hz (by change z<q+26 ∨ q+35 ≤ z;omega) (by change z<q+58 ∨ q+67 ≤ z;omega))
  have smalls (z : ℕ) (hz : 128 ≤ z) (up : z<160) : u.mem z=s.mem z := frame z hz (.inl (by omega))
  have far (z : ℕ) (fz : q+67 ≤ z) : u.mem z=s.mem z := frame _ (by omega) (.inr fz)
  obtain ⟨eo,enew,ew⟩:=h.controls
  have et (id : ℕ) (hi : id∈one l++one r) : u.mem (widths U+id)=s.mem (widths U+id) ∧ u.mem (sideBase U H row+id)=s.mem (sideBase U H row+id) :=
    ⟨frame _ (by omega) (.inl (ew id hi)),far _ (by omega)⟩
  have recU : Record op name pre suf u := by
    obtain ⟨h0,h1,h2,h3,h4⟩:=rect
    exact ⟨(frU _ (by decide) (by decide) (by decide)).trans h0,(frU _ (by decide) (by decide) (by decide)).trans h1,
      (frU _ (by decide) (by decide) (by decide)).trans h2,(frU _ (by decide) (by decide) (by decide)).trans h3,(frU _ (by decide) (by decide) (by decide)).trans h4⟩
  have Eold : edgeCells a.R (widths U) (sideBase U H row) bo before.length w side u l r := transferEdges eo et
  have Enew : edgeCells a.R (widths U) (sideBase U H row) bn after.length w side u l r := transferEdges enew et
  have oldData:=bandWords h.oldWords (d:=u) (fun z hz=>far z (by unfold active at hz;omega))
  have newData:=bandWords h.newWords (d:=u) (fun z hz=>far z (by unfold active at hz;omega))
  obtain ⟨ok,o,ko,oldRun,oi,oo,so,fo⟩:=surrounding a.R oldMiddle removeCell oldSpan bo (widths U) (sideBase U H row) before w side l r u
    ⟨by decide,by change 149<a.R;omega⟩ ⟨by decide,by change 146<a.R;omega⟩ ⟨by decide,by change 151+1 < bo-3;omega⟩
    ((smalls _ (by decide) (by decide)).trans cbo) ((smalls _ (by decide) (by decide)).trans cm) ob tablesOK
    ⟨recU.1,recU.2.1,uw,us⟩ oldData Eold
  have noReg {z : ℕ} (big : 128 ≤ z) : z∉fringeRegs := by
    have m : ∀n∈fringeRegs,n<64 := by decide
    intro hh;have :=m z hh;omega
  have regO (k : ℕ) (low : k<64) (clear : k∉fringeRegs) : o.mem k=u.mem k :=
    fo _ clear (by change k≠151;omega) (by change k≠151+1;omega) (by unfold active;omega)
  have oldHeader (z : ℕ) (big : 128 ≤ z) (tiny : z<151) : o.mem z=s.mem z :=
    (fo _ (noReg big) (by change z≠151;omega) (by change z≠151+1;omega) (by unfold active;omega)).trans (smalls _ big (by omega))
  have odata:=bandWords newData (d:=o) (by
    intro z hz
    have big : q+67 ≤ z := by unfold active at hz;omega
    exact fo _ (noReg (by omega)) (by change z≠151;omega) (by change z≠151+1;omega) (fun old=>h.disjoint z old hz))
  have OE : edgeCells a.R (widths U) (sideBase U H row) bn after.length w side o l r := transferEdges Enew (by
    intro id hid;have A:=Eold id hid
    have high : 160 ≤ widths U+id := by unfold widths;omega
    exact ⟨fo _ (noReg (by omega)) (by change _≠151;omega) (by change _≠151+1;omega) A.2.2.2.2.1,
      fo _ (noReg (by omega)) (by change _≠151;omega) (by change _≠151+1;omega) A.2.2.2.2.2.1⟩)
  obtain ⟨ak,d,kd,newRun,di,doo,sd,fd⟩:=surrounding a.R newMiddle lengthCell newSpan bn (widths U) (sideBase U H row) after w side l r o
    ⟨by decide,by change 150<a.R;omega⟩ ⟨by decide,by change 148<a.R;omega⟩ ⟨by decide,by change 153+1 < bn-3;omega⟩
    ((oldHeader _ (by decide) (by decide)).trans cbn) ((oldHeader _ (by decide) (by decide)).trans cn) nb tablesOK
    ⟨(regO _ (by decide) (by decide)).trans recU.1,(regO _ (by decide) (by decide)).trans recU.2.1,
      (regO _ (by decide) (by decide)).trans uw,(regO _ (by decide) (by decide)).trans us⟩ odata OE
  have regD (k : ℕ) (low : k<64) (clear : k∉fringeRegs) : d.mem k=u.mem k :=
    (fd _ clear (by change k≠153;omega) (by change k≠153+1;omega) (by unfold active;omega)).trans (regO k low clear)
  have record : Record op name pre suf d :=
    ⟨(regD _ (by decide) (by decide)).trans recU.1,(regD _ (by decide) (by decide)).trans recU.2.1,
      (regD _ (by decide) (by decide)).trans recU.2.2.1,(regD _ (by decide) (by decide)).trans recU.2.2.2.1,
      (regD _ (by decide) (by decide)).trans recU.2.2.2.2⟩
  have oldFinal : span d.mem oldSpan bo w side l r before := spanFrame ob.1 so (by
    intro z pos
    rcases pos with rfl|rfl|band
    · exact fd _ (by decide) (by decide) (by decide) (by unfold active oldSpan;omega)
    · exact fd _ (by decide) (by decide) (by decide) (by unfold active oldSpan;omega)
    · have large : q+67 ≤ z := by unfold active at band;omega
      exact fd _ (noReg (by omega)) (by change z≠153;omega) (by change z≠153+1;omega) (h.disjoint z band))
  have out : DualPatchFringes.Output op U i bo bn x dec name before after w side s d := by
    refine ⟨di.trans (oi.trans (ui.trans vi)),doo.trans (oo.trans (uo.trans vo)),record,oldFinal,sd,?_⟩
    intro z hz
    obtain ⟨lo,avoid,gap1,gap2,oldClear,newClear⟩:=hz
    change z<151 ∨ 153+2 ≤ z at avoid
    exact (fd _ (noReg lo) (by change z≠153;omega) (by change z≠153+1;omega) newClear).trans
      ((fo _ (noReg lo) (by change z≠151;omega) (by change z≠151+1;omega) oldClear).trans
        ((frU _ (by omega) (by omega) (by omega)).trans (frameV _ lo (by omega) (by omega))))
  cases ev with
  | seq e1 e2=>exact ⟨_,d,by omega,.seq e1 (.seq e2 (.seq eu (.seq oldRun newRun))),out⟩
end
private theorem roomDual (mode : Pass) : (DualPatchFringes.program mode).room := by
  have oneRoom (mid len dst : ℕ) : (oneSide mid len dst).room := by
    refine ⟨?_,?_,native_edit_fringe_records.2.1.2,?_,?_⟩ <;> norm_num [Cmd.room,Expr.need,loadWord]
  refine ⟨?_,native_edit_fringe_records.1.2 mode,?_,oneRoom ..,oneRoom ..⟩
  · norm_num [contextArgs,setAll,Cmd.room,Expr.need,scratchExpr,loadWord,slotExpr]
  · norm_num [tables,setAll,Cmd.room,Expr.need,loadWord,slotExpr]

theorem solution (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow) (x : Table) (done : Finset ℕ)
    (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (i bo bn : ℕ) (before after : List ℕ) (width : ℕ→ℕ) (side : ℕ→Bool) :
    let cmd:=DualPatchFringes.program (NativeParseInfo.kind op)
    let T:=96*(levels (form x)+1)+82
    cmd.room ∧ (∀ s : NatState,DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after width side s →
      ∃ (k : ℕ) (d : NatState),k ≤ T ∧ BEval a.R cmd s k d ∧ DualPatchFringes.Output op U i bo bn x dec name before after width side s d) ∧
    ∀ (σ w : ℕ),a.R=cap σ → 8*(cmd.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc (cmd.emit.code pc) →
      DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after width side (FixedScaleController.observe c) →
      ∃ k,k ≤ (cmd.emit.size+2)*T ∧ let d:=run P ω c k
        d.pc=pc+cmd.emit.size ∧ DualPatchFringes.Output op U i bo bn x dec name before after width side (FixedScaleController.observe c) (FixedScaleController.observe d) ∧
        (∀ l<k,¬IsCompleted P (run P ω c l)) ∧ ∀ l ≤ k,(run P ω c l).coinPos=c.coinPos ∧ usedCells (run P ω c l) ≤ usedCells c+l := by
  let cmd:=DualPatchFringes.program (NativeParseInfo.kind op)
  have room_ : cmd.room := roomDual _
  refine ⟨room_,fun _ h=>full h,?_⟩
  intro σ bits capEq wide P ω pc c pcEq code args
  obtain ⟨k,v,tm,ev,out⟩:=full args
  rw [capEq] at ev
  obtain ⟨steps,cost,endpc,match_,inter,peak⟩:=native_command_link cmd room_ σ bits wide _ v k ev P ω pc c pcEq code ⟨fun _ _=>rfl,rfl,rfl⟩
  let d:=FixedScaleController.observe (run P ω c steps)
  have agree (j : ℕ) (ok : Outside 64 j) : d.mem j=v.mem j := match_.mem j ok
  obtain ⟨vi,vo,recV,so,sn,frame⟩:=out
  refine ⟨steps,cost.trans (Nat.mul_le_mul_left _ tm),endpc,⟨match_.input.trans vi,match_.output.trans vo,?_,?_,?_,?_⟩,fun l hl=>(inter l hl).2.2,peak⟩
  · obtain ⟨a,b,c0,e,f⟩:=recV
    exact ⟨(agree _ (.inl (by decide))).trans a,(agree _ (.inl (by decide))).trans b,(agree _ (.inl (by decide))).trans c0,
      (agree _ (.inl (by decide))).trans e,(agree _ (.inl (by decide))).trans f⟩
  · apply spanFrame args.oldWindow.1 so
    intro z h;apply agree z (.inr ?_)
    rcases h with rfl|rfl|act
    · decide
    · decide
    · have h:=args.oldWindow.1;unfold active at act;omega
  · apply spanFrame args.newWindow.1 sn
    intro z h;apply agree z (.inr ?_)
    rcases h with rfl|rfl|act
    · decide
    · decide
    · have h:=args.newWindow.1;unfold active at act;omega
  · intro j hj;exact (agree j (.inr hj.1)).trans (frame j hj)
