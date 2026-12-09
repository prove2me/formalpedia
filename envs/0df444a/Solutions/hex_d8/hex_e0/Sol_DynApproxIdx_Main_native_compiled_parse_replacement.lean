-- Prove2me | solution 1 for DynApproxIdx.Main.native_compiled_parse_replacement
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:28:04.585214+00:00
-- url     : https://prove2.me/submissions/b758d367-58fc-4e2d-872c-7ff90a47f43c

import Definitions.hex_ff.hex_38.Def_DynApproxIdx_Main_NativeCompiledParseEdit
import Theorems.hex_e5.hex_c3.Thm_DynApproxIdx_Main_native_parse_replacement_tree
import Theorems.hex_fa.hex_13.Thm_DynApproxIdx_Main_native_persistent_measured_splice
import Theorems.hex_6c.hex_00.Thm_DynApproxIdx_Main_measured_sequence_relabelling
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynApproxIdx.Main DynApproxIdx.Main.NativeCompiledParseEdit DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.MeasuredCompanionSweep
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM DynBrooks
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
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

private theorem nodes_copy {B R top : ℕ} {p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    (same : ∀j,128 ≤ j → j<top → m' j=m j) : nodes m' p t=nodes m p t := by
  induction t generalizing p with
  | tip _ _=>rfl
  | fork ar a b ia ib=>
    have H:=header _ heap
    simp only [nodes,same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),ia heap.2.2.2.1,ib heap.2.2.2.2]
private theorem rec_copy {mode : Pass} {B R top C p : ℕ} {m m' : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t)
    (rec : atRecord mode C m p t) (source : ∀j,128 ≤ j → j<top → m' j=m j)
    (slots : ∀j,1 ≤ j → j ≤ 18 → m' (base C p+j)=m (base C p+j)) : atRecord mode C m' p t := by
  have P:=header t heap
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
    have H:=header _ heap
    change m' (p+5)∈later ∧ m' (p+6)∈later
    rw [source _ (by omega) (by omega),source _ (by omega) (by omega)]
    exact ⟨incl child.1,incl child.2⟩

private theorem priorHealthy {mode : Pass} {a : Arena} {lo hi : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (grow : lo ≤ hi) (source : ∀j,128 ≤ j → j<lo → m' j=m j)
    (slots : ∀p,p<lo → ∀j,1 ≤ j → j ≤ 18 → m' (base a.C p+j)=m (base a.C p+j)) :
    ∀p∈done,∃t,placed a.B a.R hi m' p t ∧ atRecord mode a.C m' p t ∧ children m' p done t := by
  intro p h;obtain ⟨t,heap,rec,c⟩:=health.1 p h;have P:=header t heap
  exact ⟨t,place_copy t heap grow source,rec_copy t heap rec source (slots p (by omega)),kids_copy t heap c (fun _ x=>x) source⟩

private theorem joins (a b : List Entry) : lastKey (a++b)=orderOps.combine (lastKey a) (lastKey b) := by
  cases h : b.getLast? <;> simp [lastKey,orderOps,List.getLast?_append,h]
private abbrev sequenceFacts := measured_sequence_splice Entry Measure orderOps lastKey (fun _ => rfl) joins
private theorem rawPlus (a b : List Entry) : rawMass (a++b)=rawMass a+rawMass b := by simp [rawMass]
private theorem flattenCount (t : Table) (sound : Sound orderOps t) : (flatten t).length=optCount t := by
  cases t with
  | none=>rfl
  | some z=>simpa [optCount,flatten] using (sequenceFacts.2 z.height z (sound z (by simp))).2.2.1.symm
private theorem nodes_are (m : ℕ→ℕ) (p : ℕ) (t : Bin) : SignatureProvenance.roots m p t=nodes m p t := by
  induction t generalizing p with
  | tip k id=>rfl
  | fork deg a b ia ib=>simp only [SignatureProvenance.roots,nodes,ia,ib]
private theorem putting {R r i v : ℕ} {s : NatState} (src : i<64) (val : s.mem i=v) (room : v<R) :
    BEval R (.set r (reg i)) s 1 (s.put r v) := by
  subst v;exact .set ⟨Or.inl src,room⟩
private theorem keepReg (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private theorem healthy_keep {mode : Pass} {a : Arena} {lo hi : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (grow : lo ≤ hi) (limit : lo ≤ a.limit)
    (source : ∀j,128 ≤ j → j<lo → m' j=m j)
    (allPlane : ∀p,p<a.limit → ∀j,j<20 → m' (base a.C p+j)=m (base a.C p+j)) : Healthy mode a hi m' done := by
  refine ⟨priorHealthy health grow source (fun p hp j low high=>allPlane p (by omega) _ (by omega)),?_,?_⟩
  · intro p hp;exact (allPlane p hp 0 (by decide)).trans (health.2.1 p hp)
  · intro p start hp;exact (allPlane p hp 19 (by decide)).trans (health.2.2 p (by omega) hp)
private theorem opt_at {B R before after : ℕ} (x : Table) (r t : ℕ) {s d : NatState} (source : optionPlaced B R before s r x) (grow : before ≤ after)
    (rootEq : d.mem t=s.mem r) (same : ∀j,128 ≤ j → j<before → d.mem j=s.mem j) : optionPlaced B R after d t x := by
  cases x with
  | none=>exact rootEq.trans source
  | some z=>change placed B R after d.mem (d.mem t) _;rw [rootEq];exact place_copy _ source grow same
private theorem stored_copy {R p : ℕ} {m m' : ℕ→ℕ} (t : MeasuredAnchorRAMLookup.Tree)
    (heap : MeasuredAnchorRAMLookup.stored R m p t) (agree : ∀j,128 ≤ j → m' j=m j) : MeasuredAnchorRAMLookup.stored R m' p t := by
  induction t generalizing p with
  | leaf x=>
    obtain ⟨⟨low,high,get⟩,tag,fst,snd,ef,es⟩:=heap
    exact ⟨⟨low,high,fun axis=>⟨(agree _ (by omega)).trans (get axis).1,(get axis).2⟩⟩,
      (agree _ low).trans tag,(agree _ (by omega)).trans fst,(agree _ (by omega)).trans snd,ef,es⟩
  | fork a b ia ib=>
    obtain ⟨⟨low,high,get⟩,tag,lft,lh,rh⟩:=heap
    refine ⟨⟨low,high,fun axis=>⟨(agree _ (by omega)).trans (get axis).1,(get axis).2⟩⟩,
      (agree _ low).trans tag,fun axis=>(agree _ (by omega)).trans (lft axis),?_,?_⟩
    · rw [agree _ (by omega)];exact ia lh
    · rw [agree _ (by omega)];exact ib rh

private theorem result_copy (mode : Pass) (a : Arena) (top w : ℕ) (x : Table) (done : Finset ℕ) (s d : NatState)
    (en : Enough a) (space : top+w ≤ a.limit) (result : NativeMeasuredSplice.Result mode a top w x done s)
    (equal : ∀i,Outside 64 i → d.mem i=s.mem i) : NativeMeasuredSplice.Result mode a top w x done d := by
  obtain ⟨cursor,source,root,health,out⟩:=result
  have H:=facts en
  have r:=equal 54 (Or.inl (by decide))
  have fetch (j : ℕ) (big : 128 ≤ j) := equal j (Or.inr big)
  refine ⟨(equal 6 (Or.inl (by decide))).trans cursor,opt_at x 54 54 source (by rfl) r (fun j big _=>fetch j big),?_,
    healthy_keep health (by rfl) space (fun j big _=>fetch j big) (fun p _ j _=>fetch _ (by unfold base;omega)),?_⟩
  · cases x with
    | none=>trivial
    | some t=>change d.mem 54∈done;rw [r];exact root
  · cases x with
    | none=>exact r.trans out
    | some t=>
      unfold lookupReady;rw [r]
      refine ⟨stored_copy _ out.1 fetch,?_⟩
      intro j hj;exact (fetch _ (by unfold base;omega)).trans (out.2 j hj)


private theorem opt_nodes {B R top : ℕ} (x : Table) (r t : ℕ) {s d : NatState} (source : optionPlaced B R top s r x)
    (rootEq : d.mem t=s.mem r) (same : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) :
    SignatureProvenance.optional d t x=SignatureProvenance.optional s r x := by
  cases x with
  | none=>rfl
  | some z=>
    change SignatureProvenance.roots d.mem (d.mem t) _=SignatureProvenance.roots s.mem (s.mem r) _
    rw [rootEq,nodes_are,nodes_are,nodes_copy _ source same]
private theorem allReady {a : Arena} {mode top m done p} (t : Bin) (repr : placed a.B a.R top m p t)
    (heap : Healthy mode a top m done) (root : p∈done) : nodes m p t ⊆ done := by
  induction t generalizing p with
  | tip k id=>intro j hj;obtain rfl:=Finset.mem_singleton.mp hj;exact root
  | fork deg b c ib ic=>
    obtain ⟨old,oldHeap,_,children⟩:=heap.1 p root
    obtain rfl:=unique_shape (.fork deg b c) repr old oldHeap
    intro j h;rcases Finset.mem_insert.mp h with rfl|sub
    · exact root
    · rcases Finset.mem_union.mp sub with l|r
      · exact ib repr.2.2.2.1 children.1 l
      · exact ic repr.2.2.2.2 children.2 r
private theorem input_front {a : Arena} {mode top done} (s : NatState) (x : Table) (r : ℕ) (repr : optionPlaced a.B a.R top s r x)
    (heap : Healthy mode a top s.mem done) (root : rootReady s.mem done r x) : frontier s r top done x := by
  cases x with
  | none=>intro j h;exact False.elim (Finset.notMem_empty j h)
  | some z=>
    intro j h _;change j∈SignatureProvenance.roots s.mem (s.mem r) _ at h;rw [nodes_are] at h
    exact allReady _ repr heap root h

private theorem restoreKept {j : ℕ} (hit : j∈({50,51,52,53,57,58} : Finset ℕ)) : j<64 := by simp at hit;omega
private def configured (a : Arena) (source repl i n : ℕ) (s : NatState) :=
  (((((s.put 51 repl).put 50 source).put 52 i).put 53 n).put 57 a.C).put 58 a.heightBound
private theorem afterRestore (a : Arena) (x y i n : ℕ) (s : NatState) :
    let d:=configured a x y i n s
    d.mem 50=x ∧ d.mem 51=y ∧ d.mem 52=i ∧ d.mem 53=n ∧ d.mem 57=a.C ∧ d.mem 58=a.heightBound ∧
    ∀j,j∉({50,51,52,53,57,58} : Finset ℕ) → d.mem j=s.mem j := by
  refine ⟨by simp [configured,NatState.put],by simp [configured,NatState.put],by simp [configured,NatState.put],by simp [configured,NatState.put],
    by simp [configured,NatState.put],by simp [configured,NatState.put],?_⟩
  intro j hj;simp only [Finset.mem_insert,Finset.mem_singleton] at hj;simp [configured,NatState.put,Function.update_of_ne,show j≠50 by tauto,show j≠51 by tauto,
    show j≠52 by tauto,show j≠53 by tauto,show j≠57 by tauto,show j≠58 by tauto]
private theorem restore_run (a : Arena) (x y i n : ℕ) (s : NatState) (en : Enough a) (fit : x<a.R ∧ y<a.R ∧ i<a.R ∧ n<a.R)
    (left : s.mem 44=x) (repl : s.mem 50=y) (cut : s.mem 45=i) (del : s.mem 47=n) (c : s.mem 48=a.C) (h : s.mem 49=a.heightBound) :
    BEval a.R (moveAll restore) s 6 (configured a x y i n s) := by
  have H:=facts en
  let v0:=s.put 51 y
  have h0 : BEval a.R (.set 51 (reg 50)) s 1 v0 := putting (by decide) repl (by omega)
  let v1:=v0.put 50 x
  have h1 : BEval a.R (.set 50 (reg 44)) v0 1 v1 := putting (by decide) (by simpa [v0,NatState.put] using left) (by omega)
  let v2:=v1.put 52 i
  have h2 : BEval a.R (.set 52 (reg 45)) v1 1 v2 := putting (by decide) (by simpa [v0,v1,NatState.put] using cut) (by omega)
  let v3:=v2.put 53 n
  have h3 : BEval a.R (.set 53 (reg 47)) v2 1 v3 := putting (by decide) (by simpa [v0,v1,v2,NatState.put] using del) (by omega)
  let v4:=v3.put 57 a.C
  have h4 : BEval a.R (.set 57 (reg 48)) v3 1 v4 := putting (by decide) (by simpa [v0,v1,v2,v3,NatState.put] using c) (by omega)
  let v5:=v4.put 58 a.heightBound
  have h5 : BEval a.R (.set 58 (reg 49)) v4 1 v5 := putting (by decide) (by simpa [v0,v1,v2,v3,v4,NatState.put] using h) (by omega)
  exact (.seq h0 (.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.skip v5)))))))
private theorem reg_limit {j : ℕ} (hit : j∈NativeReplacementTree.regs) : j≤57 := by
  simp [NativeReplacementTree.regs,spliceRegisters,splitRegisters,joinWorkRegs] at hit;omega
private theorem optPtr {B R top : ℕ} (r : ℕ) (x : Table) (s : NatState) (heap : optionPlaced B R top s r x) (cap : top<R) : s.mem r<R := by
  cases x with
  | none=>change s.mem r=0 at heap;omega
  | some t=>have P:=header _ heap;omega
private theorem duration_mono (a : Arena) (x y : Table) (i n k m : ℕ) (le : k ≤ m) :
    NativeMeasuredSplice.time a x y i n k ≤ NativeMeasuredSplice.time a x y i n m := by
  have h:=Nat.mul_le_mul_left (2*a.heightBound+1) (show 11*(k+spliceWords x y i n)+4≤11*(m+spliceWords x y i n)+4 by omega)
  simp only [NativeMeasuredSplice.time];omega

private theorem run_edit (mode : Pass) (a : Arena) (top q bitBase : ℕ) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (old : Finset ℕ) (s : NatState)
    (args : NativeCompiledParseEdit.Input mode a top q bitBase x i n width side rs old s) :
    ∃ k w d done,BEval a.R (NativeCompiledParseEdit.program mode) s k d ∧ k ≤ duration a x i n width side rs ∧ w ≤ allocated x i n width side rs ∧ old ⊆ done ∧
      NativeMeasuredSplice.Result mode a top w (splice orderOps x i n (build width side rs)) done d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,¬changed a top (top+w) j → d.mem j=s.mem j := by
  let y:=build width side rs
  let N:=rs.length
  have H:=facts args.arena;have start:=args.start
  have bound : top+ (wordsPerRow N*N+spliceWords x y i n) ≤ a.limit := args.capacity
  have afterQ:=args.bufferBeyond;have afterB:=args.sideBeyond
  let v:=s.put 60 top
  have prep : BEval a.R (.set 60 (reg 6)) s 1 v := putting (by decide) args.reg6 (by omega)
  have oldframe (j : ℕ) (high : 128 ≤ j) : v.mem j=s.mem j := keepReg _ _ _ _ (by omega)
  have bits : bitPlane bitBase side v.mem rs := fun r h=>(oldframe _ (by omega)).trans (args.bits r h)
  have inputWords : NativeNumericFormation.wordsAt v.mem q (buffer width rs) := fun j h=>(oldframe _ (by omega)).trans (args.inputWords j h)
  obtain ⟨k,w,d,ticks,words,built,di,doo,topD,_,heapY,goodY,items,fresh,keep⟩:=
    native_parse_replacement_tree.1.1 a.R a.B top q bitBase width side rs v start args.arena.1 (by change top+wordsPerRow N*N ≤ q;omega)
      (by change top+wordsPerRow N*N ≤ bitBase;omega) args.bufFit args.bitFit args.rowsFit args.entries bits inputWords
      ((keepReg _ _ _ _ (by decide)).trans args.reg6) ((keepReg _ _ _ _ (by decide)).trans args.reg46)
      ((keepReg _ _ _ _ (by decide)).trans args.reg57) ((keepReg _ _ _ _ (by decide)).trans args.reg58)
  let mid:=top+w
  change w≤wordsPerRow N*N at words;change k≤ticksPerRow N*N+2 at ticks
  have cap : mid+spliceWords x y i n ≤ a.limit := by dsimp [mid];omega
  have common (j : ℕ) (r : j∉NativeReplacementTree.regs) (loc : j<top ∨ mid≤j) (clean : j≠60) : d.mem j=s.mem j :=
    (keep j r loc).trans (keepReg _ _ _ _ clean)
  have oldsrc (j : ℕ) (b : 128≤j) (h : j<top) :=
    common j (fun z=>by have t:=reg_limit z;omega) (Or.inl h) (by omega)
  have plane (p j : ℕ) : d.mem (base a.C p+j)=s.mem (base a.C p+j) := by
    exact common _ (fun h=>by have t:=reg_limit h;unfold base at t;omega) (Or.inr (by unfold base;omega)) (by unfold base;omega)
  have top60 : d.mem 60=top := (keep 60 (by decide) (Or.inl (by omega))).trans (by simp [v,NatState.put])
  have r44:=(common 44 (by decide) (Or.inl (by omega)) (by decide))
  have r45:=(common 45 (by decide) (Or.inl (by omega)) (by decide)).trans args.reg45
  have r47:=(common 47 (by decide) (Or.inl (by omega)) (by decide)).trans args.reg47
  have r48:=(common 48 (by decide) (Or.inl (by omega)) (by decide)).trans args.reg48
  have r49:=(common 49 (by decide) (Or.inl (by omega)) (by decide)).trans args.reg49
  have r59:=(common 59 (by decide) (Or.inl (by omega)) (by decide)).trans args.reg59
  have rootFit:=optPtr 44 x s args.oldTree (by omega)
  have newFit:=optPtr 50 y d heapY (by change mid<a.R;omega)
  let u:=configured a (s.mem 44) (d.mem 50) i n d
  have moves:=restore_run a (s.mem 44) (d.mem 50) i n d args.arena ⟨rootFit,newFit,args.cut,args.remove⟩ r44 rfl r45 r47 r48 r49
  obtain ⟨u50,u51,u52,u53,u57,u58,keepU⟩:=afterRestore a (s.mem 44) (d.mem 50) i n d
  have remain (j : ℕ) (big : 128≤j) : u.mem j=d.mem j := keepU _ (fun h=>by have t:=restoreKept h;omega)
  have sToU (j : ℕ) (big : 128≤j) (less : j<top) : u.mem j=s.mem j := (remain _ big).trans (oldsrc _ big less)
  have uPlane (p j : ℕ) : u.mem (base a.C p+j)=s.mem (base a.C p+j) := (remain _ (by unfold base;omega)).trans (plane p j)
  have px:=opt_at x 44 50 args.oldTree (d:=u) (after:=mid) (by dsimp [mid];omega) u50 sToU
  have py:=opt_at y 50 51 heapY (d:=u) (by rfl) u51 (fun j b _=>remain j b)
  have leftFront (p : ℕ) (member : p∈SignatureProvenance.optional u 50 x) (early : p<top) : p∈old := by
    rw [opt_nodes x 44 50 args.oldTree u50 sToU] at member
    exact input_front s x 44 args.oldTree args.oldReady args.rootReady p member early
  have rightFront (p : ℕ) (member : p∈SignatureProvenance.optional u 51 y) (early : p<top) : p∈old := by
    rw [opt_nodes y 50 51 heapY u51 (fun j b _=>remain j b)] at member
    have big:=fresh p member;omega
  have rows : rowInputs x y := by
    intro e mem;rcases List.mem_append.mp mem with l|r
    · exact args.sourceKind e l
    · change e∈flatten (build width side rs) at r;rw [items] at r
      obtain ⟨row,_,rfl⟩:=List.mem_map.mp r
      cases h : side row.2 <;> simp [NativeReplacementTree.entry,h,labelAllowed]
  have pop : optCount y=N := by
    rw [←flattenCount y goodY];change (flatten (build width side rs)).length=_;rw [items,List.length_map]
  have cmd : NativeMeasuredSplice.Input mode a top mid x y i n old u := {
    arena:=args.arena,start:=start,pending:=by dsimp [mid];omega,capacity:=cap,
    count:=by rw [pop];exact args.count,cut:=args.cut,remove:=args.remove,text:=by change _+rawMass (flatten (build width side rs))<_;rw [items];exact args.text,
    height:=by rw [pop];exact args.height,rows:=rows,oldTree:=args.sound,newTree:=goodY,
    reg6:=(keepU _ (by decide)).trans topD,reg52:=u52,reg53:=u53,reg57:=u57,reg58:=u58,reg59:=(keepU _ (by decide)).trans r59,
    reg60:=(keepU _ (by decide)).trans top60,left:=px,right:=py,
    prepared:=healthy_keep args.oldReady (by rfl) (by omega) sToU (fun p _ j _=>uPlane p j),leftFrontier:=leftFront,rightFrontier:=rightFront }
  obtain ⟨j,f,z,later,work,cost,allocatedF,incl,final,zi,zo,guard⟩:=(native_persistent_measured_splice mode a top mid x y i n old).2.1 u cmd
  have full : BEval a.R (NativeCompiledParseEdit.program mode) s (1+(k+(6+j))) z := .seq prep (.seq built (.seq moves work))
  have atEnd : mid+f=top+(w+f) := by dsimp [mid];omega
  have timeMon:=duration_mono a x y i n (mid-top) (wordsPerRow N*N) (by dsimp [mid];omega)
  refine ⟨_,w+f,z,later,full,?_,?_,incl,?_,zi.trans di,zo.trans doo,?_⟩
  · change 1+(k+(6+j)) ≤ ticksPerRow N*N+9+NativeMeasuredSplice.time a x y i n (wordsPerRow N*N);omega
  · change w+f ≤ wordsPerRow N*N+spliceWords x y i n;omega
  · simpa only [NativeMeasuredSplice.Result,atEnd] using final
  · intro j avoid
    have r (h : j∈({50,51,52,53,57,58} : Finset ℕ)) : False := by
      apply avoid;right;right;simp at h ⊢;omega
    have after : z.mem j=u.mem j := guard j (fun h=>avoid (Or.inl (atEnd ▸ h)))
    have before : d.mem j=s.mem j := by
      apply common j (fun h=>avoid (Or.inr (Or.inl h))) _ (fun h=>by subst j;exact avoid (Or.inr (Or.inr (by decide))))
      by_contra ngh;push Not at ngh
      exact avoid (Or.inl (Or.inr (Or.inl (by dsimp [mid] at ngh;omega))))
    exact after.trans ((keepU j r).trans before)

private theorem code_room (mode : Pass) (a : Arena) (x y : Table) : (NativeCompiledParseEdit.program mode).room := by
  have init : (moveAll restore).room := by unfold restore;dsimp [moveAll,Cmd.room,Expr.need];decide
  exact ⟨⟨by decide,by decide⟩,native_parse_replacement_tree.1.2.1,init,(native_persistent_measured_splice mode a 0 0 x y 0 0 ∅).1⟩
private theorem exact_spelling (op : FragmentPass) (dec : ℕ→ParseSymbol) (x : Table) (i n : ℕ) (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) :
    let view:=MeasuredParseEndpoints.ops op
    let label:=fun e : Entry=>dec e.2
    MeasuredSequenceRelabelling.seq view label (splice orderOps x i n (build width side rs))=
      splice view (MeasuredSequenceRelabelling.seq view label x) i n (LocalParseSplice.fromList op (rs.map (fun r=>dec r.2))) := by
  dsimp only
  rw [(measured_sequence_relabelling orderOps (MeasuredParseEndpoints.ops op) (fun e : Entry=>dec e.2)).2.2.2.2.1,native_parse_replacement_tree.2]

theorem solution (mode : NativeNumericFormation.Pass) (a : Arena) (top q bitBase : ℕ) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (old : Finset ℕ) :
    (NativeCompiledParseEdit.program mode).room ∧
    (∀s : NatState,NativeCompiledParseEdit.Input mode a top q bitBase x i n width side rs old s →
      ∃ k w d done,BEval a.R (NativeCompiledParseEdit.program mode) s k d ∧ k ≤ duration a x i n width side rs ∧ w ≤ allocated x i n width side rs ∧ old ⊆ done ∧
        NativeMeasuredSplice.Result mode a top w (splice orderOps x i n (build width side rs)) done d ∧ d.input=s.input ∧ d.output=s.output ∧
        ∀j,¬changed a top (top+w) j → d.mem j=s.mem j) ∧
    (∀ (σ w : ℕ),a.R=cap σ → 8*((NativeCompiledParseEdit.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((NativeCompiledParseEdit.program mode).emit.code pc) →
      NativeCompiledParseEdit.Input mode a top q bitBase x i n width side rs old (SignatureArena.observe c) →
      ∃ steps words done,steps ≤ ((NativeCompiledParseEdit.program mode).emit.size+2)*duration a x i n width side rs ∧ words ≤ allocated x i n width side rs ∧ old ⊆ done ∧
        let out:=run P ω c steps
        out.pc=pc+(NativeCompiledParseEdit.program mode).emit.size ∧ NativeMeasuredSplice.Result mode a top words (splice orderOps x i n (build width side rs)) done (SignatureArena.observe out) ∧
        out.input=c.input ∧ out.output=c.output ∧ (∀j,Outside 64 j → ¬changed a top (top+words) j → out.mem j=c.mem j) ∧
        (∀q,q<steps → ¬IsCompleted P (run P ω c q)) ∧ ∀ j ≤ steps,(run P ω c j).coinPos=c.coinPos) ∧
    (∀ (op : FragmentPass) (dec : ℕ→ParseSymbol),let view:=MeasuredParseEndpoints.ops op
      let label:=fun e : Entry=>dec e.2
      MeasuredSequenceRelabelling.seq view label (splice orderOps x i n (build width side rs))=
        splice view (MeasuredSequenceRelabelling.seq view label x) i n (LocalParseSplice.fromList op (rs.map (fun r=>dec r.2)))) := by
  refine ⟨code_room mode a x (build width side rs),run_edit mode a top q bitBase x i n width side rs old,?_,fun op dec=>exact_spelling op dec x i n width side rs⟩
  intro σ w scale enough P ω pc c entry code start
  let s:=SignatureArena.observe c
  obtain ⟨k,words,d,done,work,cost,room,oldOK,stored,inp,outp,frame⟩:=run_edit mode a top q bitBase x i n width side rs old s start
  rw [scale] at work
  have relation : Matches s (view c) := ⟨fun _ _=>rfl,rfl,rfl⟩
  obtain ⟨steps,time,finish,matched,mid,coin⟩:=native_command_link _ (code_room mode a x (build width side rs)) σ w enough s d k work P ω pc c entry code relation
  let z:=run P ω c steps
  have maxSpace:=start.capacity
  exact ⟨steps,words,done,time.trans (Nat.mul_le_mul_left _ cost),room,oldOK,finish,
    result_copy mode a top words _ done d (SignatureArena.observe z) start.arena (by omega) stored matched.mem,
    matched.input.trans inp,matched.output.trans outp,fun j ex keep=>BitVec.eq_of_toNat_eq ((matched.mem j ex).trans (frame j keep)),
    fun j h=>(mid j h).2.2,fun j h=>(coin j h).1⟩
