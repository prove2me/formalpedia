-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_splice_repair
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:22:44.547466+00:00
-- url     : https://prove2.me/submissions/03d2a885-d2fe-4436-a7a9-7d99aae52afe

import Definitions.hex_df.hex_2a.Def_DynApproxIdx_Main_NativeCompanionReplay
import Theorems.hex_9c.hex_2f.Thm_DynApproxIdx_Main_native_measured_splice_repair_schedule
import Theorems.hex_20.hex_bf.Thm_DynApproxIdx_Main_native_measured_splice_companion
import Theorems.hex_44.hex_bd.Thm_DynApproxIdx_Main_native_parse_info_companion
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredCompanionSweep
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionSchedule DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.SignatureArena (Bin cell pointer)
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private theorem facts {g : Layout} (ok : Valid g) :
    128 ≤ g.lo ∧ g.lo ≤ g.hi ∧ g.hi ≤ g.C ∧ g.C+32*g.hi+32 ≤ g.jobs ∧ g.jobs+(g.hi-g.lo)+1<g.R ∧ g.depthLimit+1<g.R :=
  ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1⟩
private theorem header {B R hi m p} (t : Bin) (s : SignatureArena.placed B R hi m p t) :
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

private theorem placed_transfer {B R hi m m' p} (t : Bin) (s : SignatureArena.placed B R hi m p t)
    (same : ∀j,128 ≤ j → j<hi → m' j=m j) : SignatureArena.placed B R hi m' p t := by
  induction t generalizing p with
  | tip k n=>
    obtain ⟨lo,cap,row,leaf⟩:=s
    refine ⟨lo,cap,?_,leaf⟩
    intro j;have size:=j.isLt
    rw [same _ (by omega) (by omega),same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega)];exact row j
  | fork ar a b ia ib=>
    obtain ⟨lo,cap,row,ls,rs⟩:=s
    have l:=same (p+5) (by omega) (by omega);have r:=same (p+6) (by omega) (by omega)
    refine ⟨lo,cap,?_,by rw [l];exact ia ls,by rw [r];exact ib rs⟩
    intro j;have size:=j.isLt;rw [same _ (by omega) (by omega),l,r];exact row j

private theorem totals (mode : Pass) (t : Bin) :
    (summary mode t).count=weight .rows (weighted t) ∧ (summary mode t).raw=weight .letters (weighted t) ∧
    (summary mode t).parents ≤ (summary mode t).count ∧ (summary mode t).leading ≤ (summary mode t).count ∧ (summary mode t).trailing ≤ (summary mode t).count := by
  induction t with
  | tip k id=>exact ⟨rfl,rfl,by rfl,by rfl,by rfl⟩
  | fork ar a b ia ib=>
    obtain ⟨ca,ra,pa,la,ta⟩:=ia;obtain ⟨cb,rb,pb,lb,tb⟩:=ib
    simp only [summary,NativeParseInfo.combine,weighted,weight]
    refine ⟨by rw [ca,cb],by rw [ra,rb],by omega,?_,?_⟩ <;> split <;> omega

private theorem measures_fit (mode : Pass) {B R hi m p} (t : Bin) (heap : SignatureArena.placed B R hi m p t) (bfit : B<R)
    (fits : ∀dim,weight dim (weighted t)<R) : NativeParseInfo.Bounds R (summary mode t) := by
  induction t generalizing p with
  | tip k id=>
    have h:=header _ heap
    have tag:=heap.2.2.2.1.1
    have know:=heap.2.2.2.2
    have raw:=fits .letters
    have population:=fits .rows
    change 1<R at population
    change (decode k).1*(decode k).2<R at raw
    intro v hv;simp only [summary,NativeParseInfo.leaf,NativeParseInfo.Summary.words,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with a|a|a|a|a|a|a|a|a <;> subst v <;> omega
  | fork ar a b ia ib=>
    change ∀dim,weight dim (weighted a)+weight dim (weighted b)<R at fits
    have fa:=ia heap.2.2.2.1 (fun dim=>by have z:=fits dim;omega)
    have fb:=ib heap.2.2.2.2 (fun dim=>by have z:=fits dim;omega)
    have sa:=totals mode a;have sb:=totals mode b
    have cur:=totals mode (.fork ar a b)
    have N:=fits .rows;have W:=fits .letters
    have ac : (summary mode a).first<R := fa _ (by simp [NativeParseInfo.Summary.words])
    have bc : (summary mode b).last<R := fb _ (by simp [NativeParseInfo.Summary.words])
    have ad : (summary mode a).firstSide<R := fa _ (by simp [NativeParseInfo.Summary.words])
    have bd : (summary mode b).lastSide<R := fb _ (by simp [NativeParseInfo.Summary.words])
    have cs : (summary mode (.fork ar a b)).count<R := by change _+_<R;omega
    have rs : (summary mode (.fork ar a b)).raw<R := by change _+_<R;omega
    intro v hv
    simp only [NativeParseInfo.Summary.words,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with a|a|a|a|a|a|a|a|a <;> subst v
    all_goals first | exact ac | exact bc | exact ad | exact bd | omega

private theorem parent_fit (mode : Pass) {B R hi m p ar} {a b : Bin} (heap : SignatureArena.placed B R hi m p (.fork ar a b)) (bfit : B<R)
    (fits : ∀dim,weight dim (weighted a)+weight dim (weighted b)<R) : NativeParseInfo.fits R (summary mode a) (summary mode b) := by
  have x:=totals mode a;have y:=totals mode b;have rows:=fits .rows;have raw:=fits .letters
  exact ⟨measures_fit mode a heap.2.2.2.1 bfit (fun dim=>by have z:=fits dim;omega),
    measures_fit mode b heap.2.2.2.2 bfit (fun dim=>by have z:=fits dim;omega),by omega,by omega,by omega,by omega,by omega⟩

private theorem full_rows {B : ℕ} (mode : Pass) (g : Layout) {m current : ℕ→ℕ} (done : Finset ℕ)
    (known : cache mode B g m done) (same : ∀j,128 ≤ j → j<g.hi → current j=g.original.mem j)
    (p : ℕ) (t : Bin) (heap : SignatureArena.placed B g.R g.hi g.original.mem p t) (ready : p∈done) : allRecords g.C current m p t := by
  induction t generalizing p with
  | tip k n=>exact ⟨(known p ready _ heap).1.1,trivial⟩
  | fork ar a b ia ib=>
    have H:=header _ heap
    have l:=same (p+5) (by omega) (by omega);have r:=same (p+6) (by omega) (by omega)
    obtain ⟨localOK,children⟩:=known p ready _ heap
    change record m _ _ _ _ ∧ _;rw [l,r]
    exact ⟨localOK.1,ia _ heap.2.2.2.1 children.1,ib _ heap.2.2.2.2 children.2⟩

private theorem local_move (mode : Pass) (g : Layout) {m m' : ℕ→ℕ} (p : ℕ) (b : Bin) (old : localData mode g m p b)
    (same : ∀j,1 ≤ j → j ≤ 18 → m' (base g.C p+j)=m (base g.C p+j)) : localData mode g m' p b := by
  refine ⟨?_,?_⟩
  · intro j;have sz:=j.isLt
    have eq : viewPtr g.C p+j=base g.C p+(1+j) := by unfold viewPtr;omega
    rw [eq,same _ (by omega) (by omega),←eq];exact old.1 j
  · intro j hi
    have sz : j<9 := hi
    have eq : base g.C p+10+j=base g.C p+(10+j) := by omega
    rw [eq,same _ (by omega) (by omega),←eq];exact old.2 j hi

private theorem cached_move (mode : Pass) (g : Layout) {B : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (known : cache mode B g m done) (same : ∀p∈done,∀j,1 ≤ j → j ≤ 18 → m' (base g.C p+j)=m (base g.C p+j)) :
    cache mode B g m' done := by
  intro p h b heap
  obtain ⟨localOK,child⟩:=known p h b heap
  exact ⟨local_move mode g p b localOK (same p h),child⟩

private def Built (mode : Pass) (g : Layout) (p : ℕ) (t : Bin) (cmd : Cmd) (s : NatState) :=
  ∃ k d,BEval g.R cmd s k d ∧ k ≤ 41 ∧ d.input=s.input ∧ d.output=s.output ∧ localData mode g d.mem p t ∧
    ∀i,(i<7 ∨ 15 < i) → (i<base g.C p+1 ∨ base g.C p+19 ≤ i) → d.mem i=s.mem i

private theorem mixed_leaf (mode : Pass) (B : ℕ) (g : Layout) (ok : Valid g) (p : ℕ) (s : NatState) (k : OrderedNameTable.Key) (n : ℕ)
    (heap : SignatureArena.placed B g.R g.hi g.original.mem p (.tip k n)) (bfit : B<g.R)
    (valid : permitted (.tip k n)) (fits : ∀dim,weight dim (weighted (.tip k n))<g.R)
    (src : s.mem 23=p) (dst : s.mem 24=base g.C p) (matchSrc : ∀j,128 ≤ j → j<g.hi → s.mem j=g.original.mem j) :
    Built mode g p (.tip k n) NativeCompanionReplay.leafCmd s := by
  have H:=facts ok;have P:=header _ heap
  have tmp:=placed_transfer _ heap matchSrc
  obtain ⟨a,rows,ai,ao,runRow,frame⟩:=(native_measured_splice_companion g.R).2.2.1 B g.hi g.C p s k n tmp bfit H.2.2.1
    (by unfold base;omega) src dst
  have source (i : ℕ) (off : i ≤ 12) : a.mem (p+i)=g.original.mem (p+i) :=
    (frame _ (Or.inl (by unfold base;omega))).trans (matchSrc _ (by omega) (by omega))
  let v:=NativeOrderedLookup.parts k
  have n1 : a.mem (p+1)=n := (source _ (by decide)).trans (P.2.2 1)
  have n2 : a.mem (p+2)=v.1 := (source _ (by decide)).trans (P.2.2 2)
  have n3 : a.mem (p+3)=v.2.1 := (source _ (by decide)).trans (P.2.2 3)
  have n4 : a.mem (p+4)=v.2.2 := (source _ (by decide)).trans (P.2.2 4)
  have a23 : a.mem 23=p := (frame _ (Or.inl (by unfold base;omega))).trans src
  have a24 : a.mem 24=base g.C p := (frame _ (Or.inl (by unfold base;omega))).trans dst
  have tag : v.1=1 ∨ v.1=2 := by cases k <;> first | exact False.elim valid | exact Or.inl rfl | exact Or.inr rfl
  have enough:=fits .letters
  change v.2.1*v.2.2<g.R at enough
  obtain ⟨j,d,cost,work,di,doo,rec,keep⟩:=native_parse_info_companion.1.1 g.R p (base g.C p) n v.2.1 v.2.2 (v.1-1) a
    P.1 (by omega) (by unfold base;omega) (by unfold base;omega) heap.2.2.2.2
    (heap.2.2.2.1.2.1.trans bfit) (heap.2.2.2.1.2.2.trans bfit) enough (by omega) a23 a24 n1 (by omega) n3 n4
  refine ⟨_,d,.seq rows work,by omega,di.trans ai,doo.trans ao,⟨?_,rec⟩,?_⟩
  · intro idx;have z:=idx.isLt
    have same :=keep (viewPtr g.C p+idx) (by unfold viewPtr base;omega) (Or.inl (by unfold viewPtr;omega))
    rw [same];exact runRow idx
  · intro i low outside;exact (keep i low (by omega)).trans (frame i (by omega))

private theorem mixed_fork (mode : Pass) (B : ℕ) (g : Layout) (ok : Valid g) (p ar : ℕ) (s : NatState) (a b : Bin)
    (heap : SignatureArena.placed B g.R g.hi g.original.mem p (.fork ar a b)) (bfit : B<g.R) (fits : ∀dim,weight dim (weighted (.fork ar a b))<g.R)
    (done : Finset ℕ) (known : cache mode B g s.mem done) (left : g.original.mem (p+5)∈done) (right : g.original.mem (p+6)∈done)
    (dst : s.mem 24=base g.C p) (lhs : s.mem 25=base g.C (g.original.mem (p+5))) (rhs : s.mem 26=base g.C (g.original.mem (p+6)))
    (matchSrc : ∀j,128 ≤ j → j<g.hi → s.mem j=g.original.mem j) :
    Built mode g p (.fork ar a b) (.seq MeasuredSpliceCompanion.forkCmd (NativeParseInfo.parentCmd mode)) s := by
  let l:=g.original.mem (p+5);let r:=g.original.mem (p+6)
  have H:=facts ok;have P:=header _ heap;have ldata:=heap.2.2.2.1;have rdata:=heap.2.2.2.2
  have L:=header _ ldata;have V:=header _ rdata
  change 128 ≤ l ∧ l+13 ≤ g.hi ∧ _ at L;change 128 ≤ r ∧ r+13 ≤ g.hi ∧ _ at V
  have pl : s.mem (p+5)=l :=matchSrc _ (by omega) (by omega)
  have pr : s.mem (p+6)=r :=matchSrc _ (by omega) (by omega)
  have native:= (native_measured_splice_companion g.R).2.2.2.1 B g.hi g.C p ar s a b
    (placed_transfer _ heap matchSrc) H.2.2.1 (by unfold base;omega) dst
  rw [pl,pr] at native
  obtain ⟨z,rows,zi,zo,built,frame⟩:=native lhs rhs (full_rows mode g done known matchSrc _ _ ldata left)
    (full_rows mode g done known matchSrc _ _ rdata right) fits
  have readInfo (q : ℕ) (u : Bin) (h : q∈done) (label : SignatureArena.placed B g.R g.hi g.original.mem q u) :
      NativeParseInfo.stored z.mem (base g.C q) (summary mode u) := by
    intro i hi;have index : i<9 := hi
    have diff : base g.C q+10+i<base g.C p+1 ∨ base g.C p+10 ≤ base g.C q+10+i := by unfold base;omega
    exact (frame _ diff).trans ((known q h _ label).1.2 i hi)
  have z24 : z.mem 24=base g.C p := (frame _ (Or.inl (by unfold base;omega))).trans dst
  have z25 : z.mem 25=base g.C l := (frame _ (Or.inl (by unfold base;omega))).trans lhs
  have z26 : z.mem 26=base g.C r := (frame _ (Or.inl (by unfold base;omega))).trans rhs
  obtain ⟨j,d,cost,work,di,doo,rec,keep⟩:=native_parse_info_companion.1.2.1 mode g.R (base g.C l) (base g.C r) (base g.C p)
    (summary mode a) (summary mode b) z (by unfold base;omega) (by unfold base;omega) (by unfold base;omega) (by unfold base;omega)
    (by unfold base;omega) (by unfold base;omega) (parent_fit mode heap bfit fits) z25 z26 z24 (readInfo _ _ left ldata) (readInfo _ _ right rdata)
  refine ⟨_,d,.seq rows work,by omega,di.trans zi,doo.trans zo,⟨?_,rec⟩,?_⟩
  · intro idx;have z:=idx.isLt
    have same :=keep (viewPtr g.C p+idx) (by unfold viewPtr base;omega) (Or.inl (by unfold viewPtr;omega))
    rw [same];exact built idx
  · intro i low outside;exact (keep i low (by omega)).trans (frame i (by omega))

private theorem little (R : ℕ) (s : NatState) (p : ℕ) (h : p<64) (v : s.mem p<R) : (reg p).small R s.mem := ⟨Or.inl h,v⟩
private theorem setting {R p v : ℕ} {s : NatState} {e : Expr} (fit : e.small R s.mem) (ok : e.eval s.mem=v) :
    BEval R (.set p e) s 1 (s.put p v) := by rw [←ok];exact .set fit
private theorem readCell (R : ℕ) (s : NatState) (r p col v : ℕ) (lo : r<64) (addr : s.mem r=p) (big : 128 ≤ p) (cap : p+col<R)
    (val : s.mem (p+col)=v) (small : v<R) :
    (cell r col).small R s.mem ∧ (cell r col).eval s.mem=v := by
  simp [cell,pointer,Expr.eval,Expr.small,Op.nat,Outside,lo,addr,val,small];omega
private theorem keepReg (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private theorem evalPtr {g : Layout} (ok : Valid g) (s : NatState) (x : Expr) (value : ℕ) (register : s.mem 20=g.C)
    (checked : x.small g.R s.mem) (eq : x.eval s.mem=value) : (ptr x).small g.R s.mem ∧ (ptr x).eval s.mem=base g.C value := by
  have H:=facts ok
  exact ⟨⟨little _ _ _ (by decide) (by omega),by change (32<g.R) ∧ x.small g.R s.mem;exact ⟨by omega,checked⟩⟩,
    by change s.mem 20+32*x.eval s.mem=g.C+32*value;rw [register,eq]⟩

private def Dispatch (mode : Pass) (g : Layout) (p : ℕ) (t : Bin) (s : NatState) :=
  ∃ k d,BEval g.R (.ifLt 0 (cell 23 0) (parentCmd mode) NativeCompanionReplay.leafCmd) s k d ∧ k ≤ 44 ∧
    d.input=s.input ∧ d.output=s.output ∧ localData mode g d.mem p t ∧
    ∀i,(i<7 ∨ 15 < i) → i≠25 → i≠26 → (i<base g.C p+1 ∨ base g.C p+19 ≤ i) → d.mem i=s.mem i

private theorem dispatch (mode : Pass) (B : ℕ) (g : Layout) (ok : Valid g) (bfit : B<g.R) (p : ℕ) (t : Bin) (s : NatState)
    (heap : SignatureArena.placed B g.R g.hi g.original.mem p t) (compat : permitted t) (fits : ∀dim,weight dim (weighted t)<g.R)
    (done : Finset ℕ) (known : cache mode B g s.mem done) (gate : children g.original.mem p done t)
    (regC : s.mem 20=g.C) (src : s.mem 23=p) (dst : s.mem 24=base g.C p) (matchSrc : ∀j,128 ≤ j → j<g.hi → s.mem j=g.original.mem j) :
    Dispatch mode g p t s := by
  have H:=facts ok
  have P:=header _ heap
  have zero : (Expr.lit 0).small g.R s.mem := by change 0<g.R;omega
  cases t with
  | tip k id=>
    have tag:=readCell g.R s 23 p 0 0 (by decide) src P.1 (by omega) ((matchSrc _ (by omega) (by omega)).trans (P.2.2 0)) (by omega)
    have off : (cell 23 0).eval s.mem ≤ (Expr.lit 0).eval s.mem := by rw [tag.2];rfl
    obtain ⟨j,d,exec,cost,di,doo,rec,frame⟩:=mixed_leaf mode B g ok p s k id heap bfit compat fits src dst matchSrc
    exact ⟨_,d,.no ⟨zero,tag.1⟩ off exec,by omega,di,doo,rec,fun i h _ _ hh=>frame i h hh⟩
  | fork ar a b=>
    let l:=g.original.mem (p+5);let r:=g.original.mem (p+6)
    have L:=header _ heap.2.2.2.1;have V:=header _ heap.2.2.2.2
    change 128 ≤ l ∧ l+13 ≤ g.hi ∧ _ at L;change 128 ≤ r ∧ r+13 ≤ g.hi ∧ _ at V
    have tag:=readCell g.R s 23 p 0 1 (by decide) src P.1 (by omega) ((matchSrc _ (by omega) (by omega)).trans (P.2.2 0)) (by omega)
    have on : (Expr.lit 0).eval s.mem<(cell 23 0).eval s.mem := by rw [tag.2];change 0<1;decide
    have left:=readCell g.R s 23 p 5 l (by decide) src P.1 (by omega) (matchSrc _ (by omega) (by omega)) (by omega)
    have lptr:=evalPtr ok s (cell 23 5) l regC left.1 left.2
    let u:=s.put 25 (base g.C l);let v:=u.put 26 (base g.C r)
    have first : BEval g.R (.set 25 (ptr (cell 23 5))) s 1 u := setting lptr.1 lptr.2
    have right:=readCell g.R u 23 p 6 r (by decide) ((keepReg _ _ _ _ (by decide)).trans src) P.1 (by omega)
      ((keepReg _ _ _ _ (by omega)).trans (matchSrc _ (by omega) (by omega))) (by omega)
    have rptr:=evalPtr ok u (cell 23 6) r ((keepReg _ _ _ _ (by decide)).trans regC) right.1 right.2
    have second : BEval g.R (.set 26 (ptr (cell 23 6))) u 1 v := setting rptr.1 rptr.2
    have preserve (i : ℕ) (n : i≠25) (k : i≠26) : v.mem i=s.mem i := (keepReg _ _ _ _ k).trans (keepReg _ _ _ _ n)
    have old:=cached_move mode g known (fun _ _ _ _ _=>preserve _ (by unfold base;omega) (by unfold base;omega))
    obtain ⟨j,d,exec,cost,di,doo,rec,frame⟩:=mixed_fork mode B g ok p ar v a b heap bfit fits done old gate.1 gate.2
      ((preserve _ (by decide) (by decide)).trans dst) (by simp [v,u,NatState.put,l]) (by simp [v,NatState.put,r])
      (fun i hi up=>(preserve i (by omega) (by omega)).trans (matchSrc i hi up))
    exact ⟨_,d,.yes ⟨zero,tag.1⟩ on (.seq first (.seq second exec)),by omega,di,doo,rec,
      fun i h n k ext=>(frame i h ext).trans (preserve i n k)⟩

private theorem insertChildren (m : ℕ→ℕ) (p q : ℕ) (s : Finset ℕ) (t : Bin) (ok : children m q s t) :
    children m q (insert p s) t := by
  cases t with
  | tip _ _=>trivial
  | fork _ _ _=>exact ⟨Finset.mem_insert_of_mem ok.1,Finset.mem_insert_of_mem ok.2⟩

private def Core (g : Layout) (s : NatState) :=
  s.mem 20=g.C ∧ (∀j,128 ≤ j → j<g.hi → s.mem j=g.original.mem j)
private theorem rankFrm {g : Layout} (ok : Valid g) (i : ℕ) (low : i<64) (free : (i<7 ∨ 15 < i) ∧ (i<23 ∨ 26 < i) ∧ i≠40) : ¬writes g i := by
  have H:=facts ok;intro h;rcases h with reg|reg|rfl|⟨p,_,_,lo,hi⟩ <;> unfold base at * <;> omega
private theorem srcFrm {g : Layout} (ok : Valid g) (i : ℕ) (low : 128 ≤ i) (hi : i<g.hi) : ¬writes g i := by
  have H:=facts ok;intro h;rcases h with reg|reg|rfl|⟨p,_,_,lo,hi⟩ <;> unfold base at * <;> omega
private theorem core_keep {g : Layout} (ok : Valid g) {s d : NatState} (ctx : Core g s) (fr : frame g s d) : Core g d :=
  ⟨(fr.2.2 _ (rankFrm ok _ (by decide) (by decide))).trans ctx.1,
    fun j lo hi=>(fr.2.2 _ (srcFrm ok j lo hi)).trans (ctx.2 j lo hi)⟩
private theorem joinFrames {g : Layout} {s a b : NatState} (f : frame g s a) (h : frame g a b) : frame g s b :=
  ⟨h.1.trans f.1,h.2.1.trans f.2.1,fun j ex=>(h.2.2 _ ex).trans (f.2.2 _ ex)⟩

private theorem single_run (mode : Pass) (B : ℕ) (g : Layout) (ok : Valid g) (bfit : B<g.R) (haveAll : complete B g)
    (p addr : ℕ) (s : NatState) (ctx : Core g s) (cur : s.mem 40=addr) (big : 128 ≤ addr) (acap : addr+1<g.R) (word : s.mem addr=p)
    (range : g.lo ≤ p ∧ p<g.hi) (inTree : p∈g.reachable) (done : Finset ℕ) (known : cache mode B g s.mem done)
    (fresh : p∉done) (unlocked : MeasuredCompanionSweep.unlocked g.original.mem done p) :
    ∃ k d,BEval g.R (single mode) s k d ∧ k ≤ 47 ∧ frame g s d ∧ d.mem 40=addr+1 ∧ cache mode B g d.mem (insert p done) := by
  have H:=facts ok
  obtain ⟨t,heap,format,fits⟩:=haveAll p inTree
  have P:=header _ heap
  have kids : children g.original.mem p done t := by
    cases t with
    | tip k id=>trivial
    | fork ar a b=>
      have t1 : g.original.mem p=1 :=(header _ heap).2.2 0
      rcases unlocked with bad|both
      · omega
      · exact both
  let a:=s.put 23 p;let b:=a.put 24 (base g.C p)
  have read : (Expr.load (reg 40)).small g.R s.mem := ⟨little _ _ _ (by decide) (by omega),Or.inr (by change 128 ≤ s.mem 40;omega),
    by change s.mem (s.mem 40)<g.R;rw [cur,word];omega⟩
  have first : BEval g.R (.set 23 (.load (reg 40))) s 1 a := setting read (by change s.mem (s.mem 40)=p;rw [cur,word])
  have ptA : a.mem 23=p := by simp [a,NatState.put]
  have ptr_ok:=evalPtr ok a (reg 23) p ((keepReg _ _ _ _ (by decide)).trans ctx.1) (little _ _ _ (by decide) (by omega)) ptA
  have second : BEval g.R (.set 24 (ptr (reg 23))) a 1 b := setting ptr_ok.1 ptr_ok.2
  have pback (i : ℕ) (n : i≠23) (k : i≠24) : b.mem i=s.mem i := (keepReg _ _ _ _ k).trans (keepReg _ _ _ _ n)
  have older:=cached_move mode g known (fun _ _ _ _ _=>pback _ (by unfold base;omega) (by unfold base;omega))
  obtain ⟨j,z,work,cost,zi,zo,record,keep⟩:=dispatch mode B g ok bfit p t b heap format fits done older kids
    ((pback 20 (by decide) (by decide)).trans ctx.1) ((keepReg _ _ _ _ (by decide)).trans ptA) (by simp [b,NatState.put])
    (fun q lo hi=>(pback _ (by omega) (by omega)).trans (ctx.2 q lo hi))
  have zcur : z.mem 40=addr := (keep 40 (by omega) (by decide) (by decide) (Or.inl (by unfold base;omega))).trans ((pback 40 (by decide) (by decide)).trans cur)
  let d:=z.put 40 (addr+1)
  have up : BEval g.R (.set 40 (reg 40+1)) z 1 d :=
    setting ⟨little _ _ _ (by decide) (by omega),by change 1<g.R;omega⟩ (by change z.mem 40+1=addr+1;rw [zcur])
  have stable (i : ℕ) (n : i≠23) (k : i≠24) (free : i<7 ∨ 15 < i) (l : i≠25) (r : i≠26) (counter : i≠40)
      (outside : i<base g.C p+1 ∨ base g.C p+19 ≤ i) : d.mem i=s.mem i :=
    (keepReg z 40 _ _ counter).trans ((keep i free l r outside).trans (pback i n k))
  refine ⟨_,d,.seq first (.seq second (.seq work up)),by omega,⟨zi,zo,?_⟩,by simp [d,NatState.put],?_⟩
  · intro i avoid
    have low : ¬ (7 ≤ i ∧ i ≤ 15) := fun h=>avoid (Or.inl h)
    have high : ¬ (23 ≤ i ∧ i ≤ 26) := fun h=>avoid (Or.inr (Or.inl h))
    have no : i≠40 := fun h=>avoid (Or.inr (Or.inr (Or.inl h)))
    have data : ¬ (base g.C p+1 ≤ i ∧ i<base g.C p+19) := fun h=>avoid (Or.inr (Or.inr (Or.inr ⟨p,range.1,range.2,h⟩)))
    exact stable _ (by omega) (by omega) (by omega) (by omega) (by omega) no (by omega)
  · intro q hl u hu
    rcases Finset.mem_insert.mp hl with rfl|prior
    · obtain rfl:=unique_shape t heap u hu
      exact ⟨local_move mode g _ t record (fun j _ _=>keepReg z 40 _ _ (by unfold base;omega)),insertChildren _ _ _ _ _ kids⟩
    · have diff : q≠p := by rintro rfl;exact fresh prior
      obtain ⟨old,ch⟩:=known q prior u hu
      refine ⟨local_move mode g _ u old (fun j lo high=>stable _ (by unfold base;omega) (by unfold base;omega) (Or.inr (by unfold base;omega))
        (by unfold base;omega) (by unfold base;omega) (by unfold base;omega) (by unfold base;omega)),insertChildren _ _ _ _ _ ch⟩

private theorem jobsFrame {g : Layout} (ok : Valid g) (i : ℕ) (large : g.jobs ≤ i) : ¬writes g i := by
  have H:=facts ok;intro flip;rcases flip with reg|reg|rfl|⟨p,hp,hk,low,hi⟩ <;> unfold base at * <;> omega
private def tape (m : ℕ→ℕ) (addr : ℕ) (xs : List ℕ) := ∀ j (hj : j<xs.length),m (addr+j)=xs[j]
private theorem play_loop (mode : Pass) (B : ℕ) (g : Layout) (ok : Valid g) (bfit : B<g.R) (haveAll : complete B g)
    (asked : Finset ℕ) (inside : asked ⊆ g.reachable) {old later : Finset ℕ} {calls : List ℕ}
    (seq : Legal g.original.mem g.lo g.hi asked old calls later) :
    ∀ (addr e : ℕ) (s : NatState),Core g s → cache mode B g s.mem old → s.mem 40=addr → s.mem 39=e →
      g.jobs ≤ addr → addr+calls.length=e → e<g.R → tape s.mem addr calls →
      ∃ k d,BEval g.R (.whileLt (reg 40) (reg 39) (single mode)) s k d ∧ k ≤ 48*calls.length+1 ∧ frame g s d ∧
        d.mem 40=e ∧ cache mode B g d.mem later := by
  have H:=facts ok
  induction seq with
  | nil old=>
    intro addr e s ctx known cur last start bounds cap data
    simp only [List.length_nil,Nat.add_zero] at bounds
    have test : (reg 39).eval s.mem ≤ (reg 40).eval s.mem := by change s.mem 39 ≤ s.mem 40;omega
    exact ⟨_,s,.stop ⟨little _ _ _ (by decide) (by omega),little _ _ _ (by decide) (by omega)⟩ test,by decide,⟨rfl,rfl,fun _ _=>rfl⟩,by omega,known⟩
  | @cons old later p rest range planned fresh allow next ih=>
    intro addr e s ctx known cur last start bounds cap data
    simp only [List.length_cons] at bounds
    have lt : (reg 40).eval s.mem<(reg 39).eval s.mem := by change s.mem 40<s.mem 39;omega
    have first : s.mem addr=p := data 0 (by simp)
    obtain ⟨k,d,work,cost,fr,advanced,cached⟩:=single_run mode B g ok bfit haveAll p addr s ctx cur (by omega) (by omega) first range (inside planned) old known fresh allow
    have endSame : d.mem 39=e := (fr.2.2 _ (rankFrm ok _ (by decide) (by decide))).trans last
    have tailData : tape d.mem (addr+1) rest := by
      intro j hj
      have read:=data (j+1) (by simp;omega)
      have same:=fr.2.2 (addr+1+j) (jobsFrame ok _ (by omega))
      exact same.trans ((congrArg s.mem (by omega : addr+1+j=addr+(j+1))).trans read)
    obtain ⟨i,z,run,cst,endFrame,pos,cachedFinal⟩:=ih (addr+1) e d (core_keep ok ctx fr) cached advanced endSame (by omega) (by omega) cap tailData
    exact ⟨_,z,.more ⟨little _ _ _ (by decide) (by omega),little _ _ _ (by decide) (by omega)⟩ lt work run,by simp;omega,
      joinFrames fr endFrame,pos,cachedFinal⟩

private theorem nodes_complete {B : ℕ} {g : Layout} {p : ℕ} (t : Bin) (heap : SignatureArena.placed B g.R g.hi g.original.mem p t)
    (valid : permitted t) (fits : ∀dim,weight dim (weighted t)<g.R) :
    ∀q∈nodes g.original.mem p t,∃b,SignatureArena.placed B g.R g.hi g.original.mem q b ∧ permitted b ∧ ∀dim,weight dim (weighted b)<g.R := by
  induction t generalizing p with
  | tip k id=>
    intro q h;obtain rfl : q=p := Finset.mem_singleton.mp h
    exact ⟨_,heap,valid,fits⟩
  | fork ar a b ia ib=>
    intro q h;rcases Finset.mem_insert.mp h with rfl|sub
    · exact ⟨_,heap,valid,fits⟩
    · change ∀dim,weight dim (weighted a)+weight dim (weighted b)<g.R at fits
      rcases Finset.mem_union.mp sub with l|r
      · exact ia heap.2.2.2.1 valid.1 (fun d=>by have z:=fits d;omega) q l
      · exact ib heap.2.2.2.2 valid.2 (fun d=>by have z:=fits d;omega) q r

private theorem schedule_source {g : Layout} (ok : Valid g) (j : ℕ) (interval : 128 ≤ j ∧ j<g.hi) : ¬allowed g j := by
  have H:=facts ok;intro fl;rcases fl with (a|a|a|a)|⟨p,low,high,a|a⟩|⟨lo,hi⟩ <;> unfold base at * <;> omega
private theorem schedule_reg {g : Layout} (ok : Valid g) (j : ℕ) (room : j<64) (clear : j≠23 ∧ j≠24 ∧ j≠37 ∧ j≠39) : ¬allowed g j := by
  have H:=facts ok;intro fl;rcases fl with (a|a|a|a)|⟨p,low,high,a|a⟩|⟨lo,hi⟩ <;> unfold base at * <;> omega
private theorem schedule_data {g : Layout} (ok : Valid g) (p j : ℕ) (inside : p<g.hi) (slots : 1 ≤ j ∧ j ≤ 18) : ¬allowed g (base g.C p+j) := by
  have H:=facts ok;intro fl;rcases fl with (a|a|a|a)|⟨p,low,high,a|a⟩|⟨lo,hi⟩ <;> unfold base at * <;> omega

private theorem replay_from_schedule (mode : Pass) (B : ℕ) (g : Layout) (ok : Valid g) (bfit : B<g.R) (haveAll : complete B g)
    (old : Finset ℕ) (initCache : cache mode B g g.original.mem old) (a : Finset ℕ) (x : State)
    (inside : a ⊆ g.reachable) (seq : Legal g.original.mem g.lo g.hi a old x.callsRev.reverse x.done) (cost : x.callsRev.length ≤ g.hi-g.lo)
    (s : NatState) (img : Image g s a x) :
    ∃ k d,BEval g.R (replay mode) s k d ∧ k ≤ 48*x.callsRev.length+2 ∧ frame g s d ∧
      d.mem 40=g.jobs+x.callsRev.length ∧ cache mode B g d.mem x.done := by
  have H:=facts ok
  have c38 : s.mem 38=g.jobs := (img.keep _ (schedule_reg ok _ (by decide) (by decide))).trans ok.2.2.2.2.2.2.2.2.2.2.2.2.1
  let u:=s.put 40 g.jobs
  have init : BEval g.R (.set 40 (reg 38)) s 1 u := setting (little _ _ _ (by decide) (by omega)) c38
  have oldData : cache mode B g u.mem old := by
    intro p member t heap;obtain ⟨record,child⟩:=initCache p member t heap
    have P:=header _ heap
    refine ⟨local_move mode g p t record (fun j lo hi=>?_),child⟩
    exact (keepReg s 40 _ _ (by unfold base;omega)).trans (img.keep _ (schedule_data ok p j (by omega) ⟨lo,hi⟩))
  have setup : frame g s u := ⟨rfl,rfl,fun j ex=>keepReg _ _ _ _ (by intro h;exact ex (Or.inr (Or.inr (Or.inl h))))⟩
  have c20 : s.mem 20=g.C := (img.keep _ (schedule_reg ok _ (by decide) (by decide))).trans ok.2.2.2.2.2.2.2.1
  have ctx : Core g s := ⟨c20,fun j lo hi=>img.keep _ (schedule_source ok j ⟨lo,hi⟩)⟩
  have data : tape u.mem g.jobs x.callsRev.reverse := by
    intro i hi;have n : i<x.callsRev.length := by simpa using hi
    exact (keepReg _ _ _ _ (by omega)).trans (img.jobs i n)
  obtain ⟨k,d,loop,cst,fr,last,cached⟩:=play_loop mode B g ok bfit haveAll a inside seq g.jobs (g.jobs+x.callsRev.length) u
    (core_keep ok ctx setup) oldData (by simp [u,NatState.put]) ((keepReg _ _ _ _ (by decide)).trans img.ending) (by omega) (by simp) (by omega) data
  exact ⟨_,d,.seq init loop,by simp at cst;omega,joinFrames setup fr,last,cached⟩

private theorem newRoom (mode : Pass) (g : Layout) (old : Finset ℕ) : (NativeCompanionReplay.program mode).room := by
  have data:=native_measured_splice_companion g.R
  have info:=native_parse_info_companion.1
  have ls : NativeCompanionReplay.leafCmd.room := ⟨data.1,info.2.2.1⟩
  have ps : (parentCmd mode).room := ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,data.2.1,info.2.2.2 mode⟩
  have each : (single mode).room := ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,
    ⟨⟨by decide,by decide⟩,ps,ls⟩,⟨by decide,by decide⟩⟩
  exact ⟨(native_measured_splice_repair_schedule g old).1,⟨by decide,by decide⟩,⟨by decide,by decide⟩,each⟩

private theorem completionFrame {g : Layout} (ok : Valid g) (p : ℕ) : ¬writes g (base g.C p) := by
  have H:=facts ok;intro flip;rcases flip with reg|reg|reg|⟨q,hq,hk,low,hi⟩ <;> unfold base at * <;> omega

private theorem finish_at (mode : Pass) (B : ℕ) (g : Layout) (ok : Valid g) (bfit : B<g.R) (old : Finset ℕ) (t : Bin)
    (heap : SignatureArena.placed B g.R g.hi g.original.mem g.root t) (fits : ∀dim,weight dim (weighted t)<g.R)
    (d : NatState) (x : State) (ident : x=repair g.original.mem g.lo g.hi g.root g.depthLimit old)
    (startReady : g.root∈x.done) (ready : cache mode B g d.mem x.done) (current : Core g d)
    (flags : ∀p,p<g.hi → d.mem (base g.C p)=bit x.done p) (e39 : d.mem 39=g.jobs+x.callsRev.length) (e40 : d.mem 40=d.mem 39)
    (m : ℕ→ℕ) (related : ∀i,Outside 64 i → m i=d.mem i) : finished mode B g old t m := by
  have H:=facts ok
  have after:=cached_move mode g ready (m':=m) (fun p _ j _ _=>related _ (Or.inr (by unfold base;omega)))
  have rows:=full_rows mode g x.done after (current:=g.original.mem) (fun _ _ _=>rfl) g.root t heap startReady
  have nativeRow:=(native_measured_splice_companion g.R).2.2.2.2.1 B g.hi g.C g.root g.original.mem m t heap bfit (by unfold base;omega) rows fits
  unfold finished;rw [←ident]
  exact ⟨startReady,after,nativeRow,(after _ startReady t heap).1.2,fun p hp=>(related _ (Or.inr (by unfold base;omega))).trans (flags p hp),
    (related 39 (Or.inl (by decide))).trans e39,(related 40 (Or.inl (by decide))).trans (e40.trans (related 39 (Or.inl (by decide))).symm),
    fun j lo hi=>(related j (Or.inr lo)).trans (current.2 j lo hi)⟩

private theorem execute_repair (mode : Pass) (B : ℕ) (g : Layout) (old : Finset ℕ) (t : Bin)
    (ok : Valid g) (bfit : B<g.R) (heap : SignatureArena.placed B g.R g.hi g.original.mem g.root t)
    (reach : g.reachable=nodes g.original.mem g.root t) (compat : permitted t) (fits : ∀dim,weight dim (weighted t)<g.R)
    (known : cache mode B g g.original.mem old) (prev : previous g.original.mem g.lo old g.root t) (bound : depth t ≤ g.depthLimit)
    (s : NatState) (start : Image g s ∅ ⟨old,[]⟩) :
    ∃ k d,BEval g.R (NativeCompanionReplay.program mode) s k d ∧ k ≤ budget g ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀m : ℕ→ℕ,(∀i,Outside 64 i → m i=d.mem i) → finished mode B g old t m) ∧
      ∀i,¬allowed g i → ¬writes g i → d.mem i=s.mem i := by
  have H:=facts ok
  let a:=demands g.original.mem g.lo g.hi g.root g.depthLimit
  let x:=repair g.original.mem g.lo g.hi g.root g.depthLimit old
  have S:=native_measured_splice_repair_schedule g old
  obtain ⟨rootOK,cover,legal,_,count,_⟩:= (S.2.2.2 B t heap).2 ok.2.1 prev bound
  obtain ⟨j,v,prepare,time,img⟩:=S.2.1 s ok start
  have haveAll : complete B g := by intro p h;rw [reach] at h;exact nodes_complete t heap compat fits p h
  have inside : a ⊆ g.reachable := by rw [reach];exact cover
  obtain ⟨k,d,play,cost,fr,last,cached⟩:=replay_from_schedule mode B g ok bfit haveAll old known a x inside legal count v img
  have v39:=img.ending
  have d39 : d.mem 39=g.jobs+x.callsRev.length := (fr.2.2 _ (rankFrm ok _ (by decide) (by decide))).trans v39
  have ctx : Core g v := ⟨(img.keep _ (schedule_reg ok _ (by decide) (by decide))).trans ok.2.2.2.2.2.2.2.1,
    fun j lo hi=>img.keep _ (schedule_source ok j ⟨lo,hi⟩)⟩
  refine ⟨_,d,.seq prepare play,?_,fr.1.trans (img.input.trans start.input.symm),fr.2.1.trans (img.output.trans start.output.symm),?_,?_⟩
  · unfold budget
    change x.callsRev.length ≤ _ at count
    omega
  · exact finish_at mode B g ok bfit old t heap fits d x rfl rootOK cached (core_keep ok ctx fr)
      (fun p hp=>(fr.2.2 _ (completionFrame ok p)).trans (img.flag p hp)) d39 (last.trans d39.symm)
  · intro i sch rep;exact (fr.2.2 i rep).trans ((img.keep i sch).trans (start.keep i sch).symm)

theorem solution (mode : NativeNumericFormation.Pass) (B : ℕ) (g : Layout) (old : Finset ℕ) (t : SignatureArena.Bin) :
    (NativeCompanionReplay.program mode).room ∧
    (Valid g → B<g.R → SignatureArena.placed B g.R g.hi g.original.mem g.root t →
      g.reachable=nodes g.original.mem g.root t → permitted t → (∀dim,weight dim (weighted t)<g.R) →
      cache mode B g g.original.mem old → previous g.original.mem g.lo old g.root t → depth t ≤ g.depthLimit →
      ∀ (s : NatState),Image g s ∅ ⟨old,[]⟩ →
      (∃ k d,BEval g.R (NativeCompanionReplay.program mode) s k d ∧ k ≤ budget g ∧ d.input=s.input ∧ d.output=s.output ∧
        finished mode B g old t d.mem ∧ ∀i,¬allowed g i → ¬writes g i → d.mem i=s.mem i) ∧
      ∀ (σ w : ℕ),g.R=cap σ → 8*((NativeCompanionReplay.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((NativeCompanionReplay.program mode).emit.code pc) → Matches s (view c) →
        ∃ steps,steps ≤ ((NativeCompanionReplay.program mode).emit.size+2)*budget g ∧ let out:=run P ω c steps
          out.pc=pc+(NativeCompanionReplay.program mode).emit.size ∧ finished mode B g old t (fun j=>(out.mem j).toNat) ∧ out.input=c.input ∧ out.output=c.output ∧
          (∀ j,Outside 64 j → ¬allowed g j → ¬writes g j → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) := by
  refine ⟨newRoom mode g old,?_⟩
  intro ok bfit heap reach format fits known prev depth s img
  obtain ⟨k,d,work,cost,di,doo,cert,fr⟩:=execute_repair mode B g old t ok bfit heap reach format fits known prev depth s img
  refine ⟨⟨k,d,work,cost,di,doo,cert d.mem (fun _ _=>rfl),fr⟩,?_⟩
  intro σ w scale wide P ω pc c entry code matchIn
  rw [scale] at work
  obtain ⟨steps,time,finish,matched,progress,coins⟩:=native_command_link _ (newRoom mode g old) σ w wide s d k work P ω pc c entry code matchIn
  exact ⟨steps,time.trans (Nat.mul_le_mul_left _ cost),finish,cert _ matched.mem,matched.input.trans (di.trans matchIn.input.symm),
    matched.output.trans (doo.trans matchIn.output.symm),fun j ext a b=>BitVec.eq_of_toNat_eq ((matched.mem j ext).trans ((fr j a b).trans (matchIn.mem j ext).symm)),
    fun i hi=>(progress i hi).2.2,fun i hi=>(coins i hi).1⟩
