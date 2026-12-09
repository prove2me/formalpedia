-- Prove2me | solution 1 for DynApproxIdx.Main.native_persistent_measured_splice
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T21:25:13.174538+00:00
-- url     : https://prove2.me/submissions/ac036e62-26e3-427e-8171-c330c926b980

import Definitions.hex_ee.hex_d0.Def_DynApproxIdx_Main_NativeMeasuredSplice
import Theorems.hex_e4.hex_40.Thm_DynApproxIdx_Main_native_measured_splice_repair
import Theorems.hex_be.hex_ac.Thm_DynApproxIdx_Main_native_splice_source_provenance
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice
import Theorems.hex_9c.hex_2f.Thm_DynApproxIdx_Main_native_measured_splice_repair_schedule
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main DynApproxIdx.Main.NativeMeasuredSplice DynApproxIdx.Main.MeasuredAnchorRAMLookup
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.MeasuredCompanionSweep
open DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionSchedule DynApproxIdx.Main.NativeCompanionReplay DynApproxIdx.Main.RangeTree.RAM DynBrooks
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
private theorem rootIn (m : ℕ→ℕ) (p : ℕ) (t : Bin) : p∈nodes m p t := by cases t <;> simp [nodes]
private theorem nodes_repr {B R top : ℕ} {p : ℕ} {m : ℕ→ℕ} (t : Bin) (heap : placed B R top m p t) :
    ∀q∈nodes m p t,∃u,placed B R top m q u := by
  induction t generalizing p with
  | tip k id=>intro q h;obtain rfl:=Finset.mem_singleton.mp h;exact ⟨_,heap⟩
  | fork ar a b ia ib=>
    intro q h;rcases Finset.mem_insert.mp h with rfl|sub
    · exact ⟨_,heap⟩
    · rcases Finset.mem_union.mp sub with l|r
      · exact ia heap.2.2.2.1 q l
      · exact ib heap.2.2.2.2 q r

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

private theorem depthGood {h : ℕ} {t : Node} (valid : Good orderOps h t) : depth (SignatureArena.encode t) ≤ 2*h := by
  induction valid with
  | leaf=>simp [tip,SignatureArena.encode,depth]
  | two va vb ia ib=>change 1+max _ _ ≤ 2*(_+1);omega
  | three va vb vc ia ib ic=>change 1+max _ (1+max _ _) ≤ 2*(_+1);omega

private theorem joins (a b : List Entry) : lastKey (a++b)=orderOps.combine (lastKey a) (lastKey b) := by
  cases h : b.getLast? <;> simp [lastKey,orderOps,List.getLast?_append,h]
private abbrev sequenceFacts := measured_sequence_splice Entry Measure orderOps lastKey (fun _ => rfl) joins
private theorem rawPlus (a b : List Entry) : rawMass (a++b)=rawMass a+rawMass b := by simp [rawMass]
private theorem flattenCount (t : Table) (sound : Sound orderOps t) : (flatten t).length=optCount t := by
  cases t with
  | none=>rfl
  | some z=>simpa [optCount,flatten] using (sequenceFacts.2 z.height z (sound z (by simp))).2.2.1.symm
private theorem rows (t : Node) : (permitted (SignatureArena.encode t) ↔ ∀e∈t.contents,labelAllowed e.1) ∧
    weight .rows (weighted (SignatureArena.encode t))=t.contents.length ∧
    weight .letters (weighted (SignatureArena.encode t))=rawMass t.contents ∧
    weight .live (weighted (SignatureArena.encode t))=t.contents.length := by
  induction t with
  | leaf e c=>rcases e with ⟨k,id⟩;simp [SignatureArena.encode,Tree.contents,permitted,weighted,weight,rowPayload,rawMass]
  | two h n m a b ia ib=>
    simp [SignatureArena.encode,Tree.contents,permitted,weighted,weight,rawPlus,ia,ib,List.mem_append]; aesop
  | three h n m a b c ia ib ic=>
    simp [SignatureArena.encode,Tree.contents,permitted,weighted,weight,rawPlus,ia,ib,ic,List.mem_append]; aesop

private theorem outProperties (x y : Table) (i n : ℕ) (gx : Sound orderOps x) (gy : Sound orderOps y) (allow : rowInputs x y)
    (R H : ℕ) (pop : optCount x+optCount y<R) (span : rawMass (flatten x)+rawMass (flatten y)<R)
    (depthFit : 2*Nat.log 2 (optCount x+optCount y+1) ≤ H) (t : Node) (eq : splice orderOps x i n y=some t) :
    permitted (SignatureArena.encode t) ∧ (∀dim,weight dim (weighted (SignatureArena.encode t))<R) ∧ depth (SignatureArena.encode t) ≤ H := by
  obtain ⟨sound,flat⟩:=sequenceFacts.1 x y i n gx gy
  rw [eq] at sound flat
  have form : t.contents=(flatten x).take i++flatten y++((flatten x).drop i).drop n := by simpa [flatten] using flat
  have countX:=flattenCount x gx;have countY:=flattenCount y gy
  have count : t.contents.length ≤ optCount x+optCount y := by rw [form];simp;omega
  have raw : rawMass t.contents<R := by
    have part:=congrArg rawMass (List.take_append_drop i (flatten x))
    have part2:=congrArg rawMass (List.take_append_drop n ((flatten x).drop i))
    rw [rawPlus] at part part2;rw [form,rawPlus,rawPlus];omega
  have fit:=rows t
  have type : ∀e∈t.contents,labelAllowed e.1 := by
    intro e mem;apply allow e;rw [form] at mem
    rcases List.mem_append.mp mem with l|r
    · rcases List.mem_append.mp l with h|h
      · exact List.mem_append_left _ (List.mem_of_mem_take h)
      · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_drop r))
  have g:=sound t (by simp)
  have size:=sequenceFacts.2 t.height t g
  have heightBound : t.height ≤ Nat.log 2 (optCount x+optCount y+1) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  exact ⟨fit.1.mpr type,fun dim=>by cases dim <;> omega,by have d:=depthGood g;omega⟩

private theorem opts_copy {B R top later : ℕ} (x : Table) (r : ℕ) {s d : NatState} (placed : optionPlaced B R top s r x)
    (grow : top ≤ later) (reg : d.mem r=s.mem r) (same : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) : optionPlaced B R later d r x := by
  cases x with
  | none=>exact reg.trans placed
  | some t=>change SignatureArena.placed _ _ _ _ _ _;rw [reg];exact place_copy _ placed grow same
private theorem nodes_are (m : ℕ→ℕ) (p : ℕ) (t : Bin) : SignatureProvenance.roots m p t=nodes m p t := by
  induction t generalizing p with
  | tip k id=>rfl
  | fork deg a b ia ib=>simp only [SignatureProvenance.roots,nodes,ia,ib]
private theorem frontier_copy {B R top lo : ℕ} (x : Table) (r : ℕ) {s d : NatState} (placed : optionPlaced B R top s r x)
    (done : Finset ℕ) (h : frontier s r lo done x) (reg : d.mem r=s.mem r) (same : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) :
    frontier d r lo done x := by
  cases x with
  | none=>exact h
  | some t=>
    change ∀p∈SignatureProvenance.roots d.mem (d.mem r) _,p<lo → p∈done
    change ∀p∈SignatureProvenance.roots s.mem (s.mem r) _,p<lo → p∈done at h
    rw [reg,nodes_are,nodes_copy _ placed same,←nodes_are];exact h

private theorem previous_of_nodes {m : ℕ→ℕ} {lo p : ℕ} {ready : Finset ℕ} (t : Bin)
    (origins : ∀j,j∈nodes m p t → j<lo → j∈ready) : previous m lo ready p t := by
  induction t generalizing p with
  | tip k n=>
    rw [previous];split
    · exact origins p (rootIn ..) (by assumption)
    · trivial
  | fork deg a b ia ib=>
    rw [previous];split
    · exact origins p (rootIn ..) (by assumption)
    · exact ⟨ia (fun j hj => origins j (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hj)))),
        ib (fun j hj => origins j (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr hj))))⟩

private theorem little (R : ℕ) (s : NatState) (p : ℕ) (h : p<64) (v : s.mem p<R) : (reg p).small R s.mem := ⟨Or.inl h,v⟩
private theorem putting {R r i v : ℕ} {s : NatState} (src : i<64) (val : s.mem i=v) (room : v<R) :
    BEval R (.set r (reg i)) s 1 (s.put r v) := by
  subst v;exact .set (little _ _ _ src room)
private theorem keepReg (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def setups : Finset ℕ := {20,21,22,35,36,38,39}
private def configured (a : Arena) (lo hi p : ℕ) (s : NatState) :=
  ((((((s.put 20 a.C).put 21 lo).put 22 hi).put 35 p).put 36 a.heightBound).put 38 a.jobs).put 39 a.jobs
private theorem afterSetup (a : Arena) (lo hi p : ℕ) (s : NatState) :
    let d:=configured a lo hi p s
    d.mem 20=a.C ∧ d.mem 21=lo ∧ d.mem 22=hi ∧ d.mem 35=p ∧ d.mem 36=a.heightBound ∧ d.mem 38=a.jobs ∧ d.mem 39=a.jobs ∧
    ∀j,j∉setups → d.mem j=s.mem j := by
  refine ⟨by simp [configured,NatState.put],by simp [configured,NatState.put],by simp [configured,NatState.put],by simp [configured,NatState.put],
    by simp [configured,NatState.put],by simp [configured,NatState.put],by simp [configured,NatState.put],?_⟩
  intro j hj;simp only [setups,Finset.mem_insert,Finset.mem_singleton] at hj;simp [configured,NatState.put,Function.update_of_ne,show j≠20 by tauto,show j≠21 by tauto,
    show j≠22 by tauto,show j≠35 by tauto,show j≠36 by tauto,show j≠38 by tauto,show j≠39 by tauto]
private theorem evalSetup (a : Arena) (lo hi p : ℕ) (s : NatState) (en : Enough a) (lt : lo ≤ hi) (space : hi ≤ a.limit) (root : p<hi)
    (c : s.mem 57=a.C) (l : s.mem 56=lo) (h : s.mem 6=hi) (r : s.mem 54=p) (height : s.mem 58=a.heightBound) (buf : s.mem 59=a.jobs) :
    BEval a.R (moveAll moves) s 7 (configured a lo hi p s) := by
  have H:=facts en
  let v0:=s.put 20 a.C
  have h0 : BEval a.R (.set 20 (reg 57)) s 1 v0 := putting (by decide) c (by omega)
  let v1:=v0.put 21 lo
  have h1 : BEval a.R (.set 21 (reg 56)) v0 1 v1 := putting (by decide) (by simpa [v0,NatState.put] using l) (by omega)
  let v2:=v1.put 22 hi
  have h2 : BEval a.R (.set 22 (reg 6)) v1 1 v2 := putting (by decide) (by simpa [v0,v1,NatState.put] using h) (by omega)
  let v3:=v2.put 35 p
  have h3 : BEval a.R (.set 35 (reg 54)) v2 1 v3 := putting (by decide) (by simpa [v0,v1,v2,NatState.put] using r) (by omega)
  let v4:=v3.put 36 a.heightBound
  have h4 : BEval a.R (.set 36 (reg 58)) v3 1 v4 := putting (by decide) (by simpa [v0,v1,v2,v3,NatState.put] using height) (by omega)
  let v5:=v4.put 38 a.jobs
  have h5 : BEval a.R (.set 38 (reg 59)) v4 1 v5 := putting (by decide) (by simpa [v0,v1,v2,v3,v4,NatState.put] using buf) (by omega)
  let v6:=v5.put 39 a.jobs
  have h6 : BEval a.R (.set 39 (reg 59)) v5 1 v6 := putting (by decide) (by simpa [v0,v1,v2,v3,v4,v5,NatState.put] using buf) (by omega)
  exact (.seq h0 (.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.skip v6))))))))

private theorem healthy_keep {mode : Pass} {a : Arena} {lo hi : ℕ} {m m' : ℕ→ℕ} {done : Finset ℕ}
    (health : Healthy mode a lo m done) (grow : lo ≤ hi) (limit : lo ≤ a.limit)
    (source : ∀j,128 ≤ j → j<lo → m' j=m j)
    (allPlane : ∀p,p<a.limit → ∀j,j<20 → m' (base a.C p+j)=m (base a.C p+j)) : Healthy mode a hi m' done := by
  refine ⟨priorHealthy health grow source (fun p hp j low high=>allPlane p (by omega) _ (by omega)),?_,?_⟩
  · intro p hp;exact (allPlane p hp 0 (by decide)).trans (health.2.1 p hp)
  · intro p start hp;exact (allPlane p hp 19 (by decide)).trans (health.2.2 p (by omega) hp)
private theorem proof_calls {m lo hi asked s xs later} (legal : Legal m lo hi asked s xs later) : ∀p∈xs,p∈asked := by
  induction legal with
  | nil=>simp
  | cons range inside fresh gate tail ih=>
    intro p member;rcases List.mem_cons.mp member with rfl|sub
    · exact inside
    · exact ih p sub
private def repairTouched (a : Arena) (lo hi j : ℕ) :=
  ((7≤j ∧ j≤15) ∨ (23≤j ∧ j≤26) ∨ j=37 ∨ j=39 ∨ j=40) ∨
    (base a.C lo ≤ j ∧ j<base a.C hi) ∨ (a.jobs ≤ j ∧ j<a.jobs+(hi-lo))
private theorem repairFrames {a : Arena} {lo hi p j : ℕ} {s : NatState} {reach : Finset ℕ}
    (avoid : ¬repairTouched a lo hi j) :
    let g : NativeCompanionSchedule.Layout:=⟨a.R,a.C,lo,hi,p,a.heightBound,a.jobs,s,reach⟩
    ¬NativeCompanionSchedule.allowed g j ∧ ¬NativeCompanionReplay.writes g j := by
  dsimp only
  unfold repairTouched at avoid
  constructor
  · intro hit;rcases hit with (r|r|r|r)|⟨q,hq,hk,r|r⟩|buf <;> unfold base at * <;> (try dsimp only at *) <;> omega
  · intro hit;rcases hit with reg|reg|reg|⟨q,hq,hk,low,high⟩ <;> unfold base at * <;> (try dsimp only at *) <;> omega
private def measurements (mode : Pass) (a : Arena) (p : ℕ) (t : Bin) (m : ℕ→ℕ) :=
  MeasuredAnchorRAMLookup.stored a.R m (viewPtr a.C p) (weighted t) ∧ NativeParseInfo.stored m (base a.C p) (summary mode t)

private theorem run_repair (mode : Pass) (a : Arena) (lo hi p : ℕ) (old : Finset ℕ) (t : Bin) (s : NatState)
    (en : Enough a) (start : 128 ≤ lo) (more : lo ≤ hi) (room : hi ≤ a.limit) (heap : placed a.B a.R hi s.mem p t)
    (compat : permitted t) (fit : ∀dim,weight dim (weighted t)<a.R) (depthOk : depth t ≤ a.heightBound)
    (known : Healthy mode a lo s.mem old) (origin : ∀j∈nodes s.mem p t,j<lo → j∈old)
    (regs : s.mem 20=a.C ∧ s.mem 21=lo ∧ s.mem 22=hi ∧ s.mem 35=p ∧ s.mem 36=a.heightBound ∧ s.mem 38=a.jobs ∧ s.mem 39=a.jobs) :
    ∃ k d later,BEval a.R (NativeCompanionReplay.program mode) s k d ∧ k ≤ (2*a.heightBound+1)*(11*(hi-lo)+4)+48*(hi-lo)+8 ∧
      d.input=s.input ∧ d.output=s.output ∧ old ⊆ later ∧ p∈later ∧ Healthy mode a hi d.mem later ∧ measurements mode a p t d.mem ∧
      (∀j,128 ≤ j → j<hi → d.mem j=s.mem j) ∧ ∀j,¬repairTouched a lo hi j → d.mem j=s.mem j := by
  have H:=facts en
  let g : NativeCompanionSchedule.Layout:=⟨a.R,a.C,lo,hi,p,a.heightBound,a.jobs,s,nodes s.mem p t⟩
  let x:=repair s.mem lo hi p a.heightBound old
  have S:=native_measured_splice_repair_schedule g old
  have init : Valid g := ⟨start,more,by change hi≤a.C;omega,by change base a.C hi+32 ≤ a.jobs;unfold base;omega,by change a.jobs+(hi-lo)+1<a.R;omega,
    en.2.2.2.2.2,rootIn ..,regs.1,regs.2.1,regs.2.2.1,regs.2.2.2.1,regs.2.2.2.2.1,regs.2.2.2.2.2.1,(S.2.2.2 a.B t heap).1⟩
  have first : Image g s ∅ ⟨old,[]⟩ := {
    input:=rfl,output:=rfl,keep:=fun _ _=>rfl,
    mark:=fun q l u=>by change s.mem (base a.C q+19)=bit ∅ q;simpa [bit] using known.2.2 q l (by change q<hi at u;omega),
    flag:=fun q h=>known.2.1 q (by change q<hi at h;omega),
    jobs:=by intro j hj;simp at hj,
    ending:=by simpa [g] using regs.2.2.2.2.2.2 }
  have initialCache : cache mode a.B g s.mem old := by
    intro q member z seen
    obtain ⟨u,put,rec,child⟩:=known.1 q member
    have same:=unique_shape u (place_copy u put more (fun _ _ _=>rfl)) z seen
    subst z;exact ⟨rec,child⟩
  have prev:=previous_of_nodes t origin
  obtain ⟨rootOK,cover,legal,_,count,domain⟩:=(S.2.2.2 a.B t heap).2 more prev depthOk
  obtain ⟨k,d,work,cost,di,doo,finished,frame⟩:=((native_measured_splice_repair mode a.B g old t).2 init en.1 heap rfl compat fit initialCache prev depthOk s first).1
  obtain ⟨rootDone,cached,row,info,flags,_,_,source⟩:=finished
  have stay (j : ℕ) (avoid : ¬repairTouched a lo hi j) : d.mem j=s.mem j :=
    let fr:=repairFrames (p:=p) (s:=s) (reach:=g.reachable) avoid
    frame j fr.1 fr.2
  have newRep (q : ℕ) (member : q∈x.done) : ∃u,placed a.B a.R hi s.mem q u := by
    change q∈(repair g.original.mem g.lo g.hi g.root g.depthLimit old).done at member
    rw [domain] at member;rcases Finset.mem_union.mp member with oldNode|job
    · obtain ⟨u,put,_⟩:=known.1 q oldNode
      exact ⟨u,place_copy u put more (fun _ _ _=>rfl)⟩
    · have called : q∈x.callsRev.reverse := List.mem_reverse.mpr (List.mem_toFinset.mp job)
      exact nodes_repr t heap q (cover (proof_calls legal q called))
  have smallOld (q : ℕ) (m : q∈old) : q<lo := by obtain ⟨u,put,_⟩:=known.1 q m;have h:=header u put;omega
  have smallNew (q : ℕ) (m : q∈x.done) : q<hi := by obtain ⟨u,put⟩:=newRep q m;have h:=header u put;omega
  have keepFuture (q j : ℕ) (future : hi ≤ q) (cap : q<a.limit) (slot : j<20) : d.mem (base a.C q+j)=s.mem (base a.C q+j) := by
    apply stay;unfold repairTouched base;omega
  have after : Healthy mode a hi d.mem x.done := by
    refine ⟨?_,?_,?_⟩
    · intro q member
      obtain ⟨u,put⟩:=newRep q member
      obtain ⟨data,child⟩:=cached q member u put
      have P:=header u put
      refine ⟨u,place_copy u put (by omega) source,⟨?_,data.2⟩,kids_copy u put child (fun _ x=>x) source⟩
      rw [source _ (by omega) (by change q+5<hi;omega),source _ (by omega) (by change q+6<hi;omega)];exact data.1
    · intro q cap;by_cases before : q<hi
      · exact flags q before
      · have no : q∉x.done := fun h=>before (smallNew q h)
        have noOld : q∉old := fun h=>by have k:=smallOld q h;omega
        simpa [bit,no,noOld] using (keepFuture q 0 (by omega) cap (by decide)).trans (known.2.1 q cap)
    · intro q future cap;exact (keepFuture q 19 future cap (by decide)).trans (known.2.2 q (by omega) cap)
  refine ⟨k,d,x.done,work,cost,di,doo,?_,rootDone,after,⟨row,info⟩,source,stay⟩
  change old ⊆ (repair g.original.mem g.lo g.hi g.root g.depthLimit old).done
  rw [domain];exact Finset.subset_union_left

private theorem spliceRegBound {j : ℕ} (hit : j∈spliceRegisters) : j≤55 := by
  simp [spliceRegisters,splitRegisters,joinWorkRegs] at hit;omega
private theorem setupRegBound {j : ℕ} (hit : j∈setups) : j<64 := by simp [setups] at hit;omega
private theorem regIncludes {j : ℕ} (hit : j∈setups) : j∈registers := by
  apply Finset.mem_union.mpr;right;simp [setups] at hit;simp;omega
private theorem repair_region (a : Arena) (lo hi j : ℕ) (hit : repairTouched a lo hi j) : touched a lo hi j := by
  rcases hit with r|block|buffer
  · left;apply Finset.mem_union.mpr;right
    simp;omega
  · exact Or.inr (Or.inr (Or.inl block))
  · exact Or.inr (Or.inr (Or.inr buffer))

private theorem run_splice (mode : Pass) (a : Arena) (lo top : ℕ) (x y : Table) (i n : ℕ) (old : Finset ℕ) (s : NatState)
    (start : Input mode a lo top x y i n old s) :
    ∃ k w d done,BEval a.R (NativeMeasuredSplice.program mode) s k d ∧ k ≤ NativeMeasuredSplice.time a x y i n (top-lo) ∧ w ≤ spliceWords x y i n ∧ old ⊆ done ∧
      NativeMeasuredSplice.Result mode a top w (splice orderOps x i n y) done d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,¬touched a lo (top+w) j → d.mem j=s.mem j := by
  have H:=facts start.arena
  have low:=start.start;have pend:=start.pending;have enough:=start.capacity
  let v:=s.put 56 lo
  have save : BEval a.R (.set 56 (reg 60)) s 1 v := putting (by decide) start.reg60 (by omega)
  have oldsrc (j : ℕ) (h : 128 ≤ j) (u : j<top) : v.mem j=s.mem j := keepReg _ _ _ _ (by omega)
  have px:=opts_copy x 50 start.left (d:=v) (by rfl) (keepReg _ _ _ _ (by decide)) oldsrc
  have py:=opts_copy y 51 start.right (d:=v) (by rfl) (keepReg _ _ _ _ (by decide)) oldsrc
  have fx:=frontier_copy x 50 start.left old start.leftFrontier (d:=v) (keepReg _ _ _ _ (by decide)) oldsrc
  have fy:=frontier_copy y 51 start.right old start.rightFrontier (d:=v) (keepReg _ _ _ _ (by decide)) oldsrc
  obtain ⟨k,w,d,ticks,words,exec,di,doo,topD,tree,origins,keep⟩:=native_splice_source_provenance a.R a.B top i n x y v start.arena.1 (by omega) (by omega)
    start.count start.cut start.remove start.oldTree start.newTree ((keepReg _ _ _ _ (by decide)).trans start.reg6) ((keepReg _ _ _ _ (by decide)).trans start.reg52)
    ((keepReg _ _ _ _ (by decide)).trans start.reg53) px py
  let hi:=top+w
  have cap : hi ≤ a.limit := by dsimp [hi];omega
  have lohi : lo ≤ hi := by dsimp [hi];omega
  have dback (j : ℕ) (unclobbered : j∉spliceRegisters) (location : j<top ∨ hi ≤ j) (unmarked : j≠56) : d.mem j=s.mem j :=
    (keep j unclobbered location).trans (keepReg _ _ _ _ unmarked)
  have oldframe (j : ℕ) (lj : 128 ≤ j) (uj : j<lo) : d.mem j=s.mem j := dback j (fun h=>by have z:=spliceRegBound h;omega) (Or.inl (by omega)) (by omega)
  have plane (p z : ℕ) : d.mem (base a.C p+z)=s.mem (base a.C p+z) := by
    have big : hi ≤ base a.C p+z := by unfold base;omega
    exact dback _ (fun h=>by have z:=spliceRegBound h;unfold base at z;omega) (Or.inr big) (by unfold base;omega)
  have live:=healthy_keep start.prepared (hi:=lo) (by omega) (by omega) oldframe (fun p _ z _=>plane p z)
  have finalFrame (j : ℕ) (avoid : ¬touched a lo hi j) : d.mem j=s.mem j := by
    have no : j∉registers := fun h=>avoid (Or.inl h)
    have ng : j∉spliceRegisters := fun h=>no (Finset.mem_union_left _ h)
    have g : ¬(lo ≤ j ∧ j<hi) := fun h=>avoid (Or.inr (Or.inl h))
    exact dback _ ng (by omega) (fun h=>by subst j;exact no (by decide))
  have small : (Expr.lit 0).small a.R d.mem := by change 0<a.R;omega
  have l56 : d.mem 56=lo := (keep 56 (by decide) (Or.inl (by omega))).trans (by simp [v,NatState.put])
  have c57 : d.mem 57=a.C := (dback _ (by decide) (Or.inl (by omega)) (by decide)).trans start.reg57
  have h58 : d.mem 58=a.heightBound := (dback _ (by decide) (Or.inl (by omega)) (by decide)).trans start.reg58
  have b59 : d.mem 59=a.jobs := (dback _ (by decide) (Or.inl (by omega)) (by decide)).trans start.reg59
  cases shape : splice orderOps x i n y with
  | none=>
    rw [shape] at tree
    change d.mem 54=0 at tree
    have test : (reg 54).eval d.mem ≤ (Expr.lit 0).eval d.mem := by change d.mem 54≤0;omega
    have branch : BEval a.R (.ifLt 0 (reg 54) (.seq (moveAll moves) (NativeCompanionReplay.program mode)) .skip) d 1 d :=
      .no ⟨small,little _ _ _ (by decide) (by omega)⟩ test (.skip _)
    have healthy:=healthy_keep start.prepared lohi (by omega) oldframe (fun p _ z _=>plane p z)
    refine ⟨_,w,d,old,.seq save (.seq exec branch),?_,words,fun _ h=>h,⟨topD,tree,trivial,healthy,tree⟩,di,doo,finalFrame⟩
    simp only [NativeMeasuredSplice.time];omega
  | some t=>
    rw [shape] at tree origins
    change placed a.B a.R hi d.mem (d.mem 54) (SignatureArena.encode t) at tree
    have P:=header _ tree
    have on : (Expr.lit 0).eval d.mem<(reg 54).eval d.mem := by change 0<d.mem 54;omega
    have cond : (Expr.lit 0).small a.R d.mem ∧ (reg 54).small a.R d.mem := ⟨small,little _ _ _ (by decide) (by omega)⟩
    let u:=configured a lo hi (d.mem 54) d
    have setup:=evalSetup a lo hi (d.mem 54) d start.arena lohi cap (by omega) c57 l56 topD rfl h58 b59
    obtain ⟨u20,u21,u22,u35,u36,u38,u39,uFrm⟩:=afterSetup a lo hi (d.mem 54) d
    have uPres (j : ℕ) (big : 128 ≤ j) : u.mem j=d.mem j := uFrm j (fun h=>by have z:=setupRegBound h;omega)
    have uHeap:=place_copy _ tree (later:=hi) (by rfl) (fun j big _=>uPres j big)
    have uReady:=healthy_keep live (hi:=lo) (by rfl) (by omega) (fun j big _=>uPres j big) (fun p _ j _=>uPres _ (by unfold base;omega))
    have cover (j : ℕ) (inTree : j∈nodes u.mem (d.mem 54) (SignatureArena.encode t)) (prior : j<lo) : j∈old := by
      rw [nodes_copy _ tree (fun j big _=>uPres j big),←nodes_are] at inTree
      rcases Finset.mem_union.mp (origins j inTree (by omega)) with left|right
      · exact fx j left prior
      · exact fy j right prior
    obtain ⟨ok,fit,dep⟩:=outProperties x y i n start.oldTree start.newTree start.rows a.R a.heightBound start.count start.text start.height t shape
    obtain ⟨h,z,done,build,cost,zi,zo,inclOld,doneRoot,healthy,data,src,safeFrame⟩:=run_repair mode a lo hi (d.mem 54) old (SignatureArena.encode t) u
      start.arena low lohi cap uHeap ok fit dep uReady cover ⟨u20,u21,u22,u35,u36,u38,u39⟩
    have operations : BEval a.R (NativeMeasuredSplice.program mode) s (1+(k+(1+(7+h)))) z :=
      .seq save (.seq exec (.yes cond on (.seq setup build)))
    have getBack (j : ℕ) (r : j=6 ∨ j=54) : z.mem j=d.mem j := by
      have ex : ¬repairTouched a lo hi j := by unfold repairTouched base;omega
      exact (safeFrame _ ex).trans (uFrm _ (by rcases r with rfl|rfl <;> decide))
    have reg54:=getBack 54 (Or.inr rfl)
    have cursor:=(getBack 6 (Or.inl rfl)).trans topD
    have zPlace : placed a.B a.R hi z.mem (z.mem 54) (SignatureArena.encode t) := by
      rw [reg54];exact place_copy _ uHeap (by rfl) src
    have finalData : lookupReady mode a z.mem 54 (some t) := by unfold lookupReady;rw [reg54];exact data
    have stamps : hi-lo ≤ top-lo+spliceWords x y i n := by dsimp [hi];omega
    have cst:=Nat.mul_le_mul_left (2*a.heightBound+1) (show 11*(hi-lo)+4 ≤ 11*(top-lo+spliceWords x y i n)+4 by omega)
    refine ⟨_,w,z,done,operations,?_,words,inclOld,⟨cursor,zPlace,?_,healthy,finalData⟩,zi.trans di,zo.trans doo,?_⟩
    · simp only [NativeMeasuredSplice.time];omega
    · change z.mem 54∈done;rw [reg54];exact doneRoot
    · intro j avoid;have reg : j∉registers := fun h=>avoid (Or.inl h)
      exact (safeFrame _ (fun h=>avoid (repair_region a lo hi j h))).trans
        ((uFrm _ (fun h=>reg (regIncludes h))).trans (finalFrame j avoid))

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
  refine ⟨(equal 6 (Or.inl (by decide))).trans cursor,opts_copy x 54 source (by rfl) r (fun j big _=>fetch j big),?_,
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

private theorem comboRoom (mode : Pass) : (NativeMeasuredSplice.program mode).room := by
  let s : NatState:=⟨fun _=>0,[],[]⟩
  let g : NativeCompanionSchedule.Layout:=⟨0,0,0,0,0,0,0,s,∅⟩
  have c:=(native_measured_splice_repair mode 0 g ∅ (.tip (.letter 0) 0)).1
  have mv : (moveAll moves).room := by unfold moves;dsimp [moveAll,Cmd.room,Expr.need];decide
  exact ⟨⟨by decide,by decide⟩,native_ordered_sequence_splice.1.2,⟨by decide,by decide⟩,⟨mv,c⟩,trivial⟩

private theorem totalTime (a : Arena) (x y : Table) (i n pend : ℕ) (gx : Sound orderOps x) (gy : Sound orderOps y) :
    let L:=Nat.log 2 (optCount x+optCount y+1)+1
    NativeMeasuredSplice.time a x y i n pend ≤ 1700*L^2+(2*a.heightBound+1)*(11*(pend+1100*L^2)+4)+48*(pend+1100*L^2)+18 ∧
    (pend≤L^2 → a.heightBound≤2*L → NativeMeasuredSplice.time a x y i n pend ≤ 120000*L^3) := by
  let L:=Nat.log 2 (optCount x+optCount y+1)+1
  have ⟨words,ticks⟩:=native_ordered_sequence_splice.2 x y i n gx gy
  change spliceWords x y i n≤1100*L^2 at words
  change spliceTicks x y i n≤1700*L^2 at ticks
  have bound:=Nat.mul_le_mul_left (2*a.heightBound+1) (show 11*(pend+spliceWords x y i n)+4≤11*(pend+1100*L^2)+4 by omega)
  change NativeMeasuredSplice.time a x y i n pend ≤ _ ∧ _
  have full : NativeMeasuredSplice.time a x y i n pend ≤ 1700*L^2+(2*a.heightBound+1)*(11*(pend+1100*L^2)+4)+48*(pend+1100*L^2)+18 := by
    simp only [NativeMeasuredSplice.time];omega
  refine ⟨full,?_⟩
  intro small shallow;change pend≤L^2 at small;change a.heightBound≤2*L at shallow
  have lp : 0<L := by dsimp [L];omega
  have square : 0<L^2 := by positivity
  have cube : L^2≤L^3 := by rw [pow_succ];exact Nat.le_mul_of_pos_right _ lp
  have product:=Nat.mul_le_mul (show 2*a.heightBound+1≤5*L by omega) (show 11*(pend+1100*L^2)+4 ≤ 12115*L^2 by omega)
  change NativeMeasuredSplice.time a x y i n pend ≤ 120000*L^3
  nlinarith only [full,small,shallow,square,cube,product]

theorem solution (mode : NativeNumericFormation.Pass) (a : Arena) (lo top : ℕ) (x y : Table) (i n : ℕ) (old : Finset ℕ) :
    (NativeMeasuredSplice.program mode).room ∧
    (∀s : NatState,Input mode a lo top x y i n old s →
      ∃ k w d done,BEval a.R (NativeMeasuredSplice.program mode) s k d ∧ k ≤ NativeMeasuredSplice.time a x y i n (top-lo) ∧ w ≤ spliceWords x y i n ∧ old ⊆ done ∧
        NativeMeasuredSplice.Result mode a top w (splice orderOps x i n y) done d ∧ d.input=s.input ∧ d.output=s.output ∧
        ∀j,¬touched a lo (top+w) j → d.mem j=s.mem j) ∧
    (∀ (σ w : ℕ),a.R=cap σ → 8*((NativeMeasuredSplice.program mode).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((NativeMeasuredSplice.program mode).emit.code pc) →
      Input mode a lo top x y i n old (SignatureArena.observe c) →
      ∃ steps words done,steps ≤ ((NativeMeasuredSplice.program mode).emit.size+2)*NativeMeasuredSplice.time a x y i n (top-lo) ∧ words ≤ spliceWords x y i n ∧ old ⊆ done ∧
        let out:=run P ω c steps
        out.pc=pc+(NativeMeasuredSplice.program mode).emit.size ∧ NativeMeasuredSplice.Result mode a top words (splice orderOps x i n y) done (SignatureArena.observe out) ∧
        out.input=c.input ∧ out.output=c.output ∧ (∀j,Outside 64 j → ¬touched a lo (top+words) j → out.mem j=c.mem j) ∧
        (∀q,q<steps → ¬IsCompleted P (run P ω c q)) ∧ ∀ q ≤ steps,(run P ω c q).coinPos=c.coinPos) ∧
    (Sound orderOps x → Sound orderOps y → let L:=Nat.log 2 (optCount x+optCount y+1)+1
      NativeMeasuredSplice.time a x y i n (top-lo) ≤ 1700*L^2+(2*a.heightBound+1)*(11*((top-lo)+1100*L^2)+4)+48*((top-lo)+1100*L^2)+18 ∧
      (top-lo≤L^2 → a.heightBound≤2*L → NativeMeasuredSplice.time a x y i n (top-lo) ≤ 120000*L^3)) := by
  refine ⟨comboRoom mode,run_splice mode a lo top x y i n old,?_,totalTime a x y i n (top-lo)⟩
  intro σ w scale width P ω pc c entry code start
  let s:=SignatureArena.observe c
  obtain ⟨k,words,d,done,work,cost,room,oldOK,stored,inp,outp,frame⟩:=run_splice mode a lo top x y i n old s start
  rw [scale] at work
  have relation : Matches s (view c) := ⟨fun _ _=>rfl,rfl,rfl⟩
  obtain ⟨steps,time,finish,matched,mid,coin⟩:=native_command_link _ (comboRoom mode) σ w width s d k work P ω pc c entry code relation
  let z:=run P ω c steps
  have maxSpace:=start.capacity
  exact ⟨steps,words,done,time.trans (Nat.mul_le_mul_left _ cost),room,oldOK,finish,
    result_copy mode a top words _ done d (SignatureArena.observe z) start.arena (by omega) stored matched.mem,
    matched.input.trans inp,matched.output.trans outp,fun j ex keep=>BitVec.eq_of_toNat_eq ((matched.mem j ex).trans (frame j keep)),
    fun q h=>(mid q h).2.2,fun q h=>(coin q h).1⟩
