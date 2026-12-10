-- Prove2me | solution 1 for DynApproxIdx.Main.native_clipped_interval_candidate_lookup
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T12:02:59.126598+00:00
-- url     : https://prove2.me/submissions/6fd38236-608d-4466-88b5-3d53bab89320

import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Definitions.hex_48.hex_71.Def_DynApproxIdx_Main_NativeIntervalLookup
import Theorems.hex_e9.hex_fa.Thm_DynApproxIdx_Main_native_test_single_interval_start
import Theorems.hex_63.hex_d1.Thm_DynApproxIdx_Main_native_interval_seed_probe
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeApproximateStart DynApproxIdx.Main.NativeApproximatePath
open DynApproxIdx.Main.NativePersistentLCE DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeFragmentSplit
open DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo
open DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.ErrataDivergence (lcp)
open DynApproxIdx.Main.FixedScaleController (PassRow rowAt rowAddress)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private abbrev W:=List ParseSymbol
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192



open DynApproxIdx.Main.NativeIntervalLookup
private theorem storedFrame {m m' : ℕ→ℕ} {p a} (h : stored m p a)
    (f : ∀i,p+10 ≤ i → i<p+19 → m' i=m i) : stored m' p a := by
  intro i hi;have small : i<9 := by simpa [Summary.words] using hi
  exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem treeFrame {R C q p} {measure : Bin→Summary} {s d : NatState} (t : Bin) (whereAt : treeAt R C q measure s.mem p t) (f : ∀j,128≤j → j<q → d.mem j=s.mem j) :
    treeAt R C q measure d.mem p t := by
  induction t generalizing p with
  | tip k id =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,_⟩:=whereAt
    exact ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,trivial⟩
  | fork deg a b ia ib =>
    obtain ⟨pl,ph,cl,ch,record,eqc,small,h1,h2⟩:=whereAt
    refine ⟨pl,ph,cl,ch,storedFrame record (fun j lo hi=>f _ (by omega) (by omega)),eqc,small,?_,?_⟩
    · rw [f (p+5) (by omega) (by omega)];exact ia h1
    · rw [f (p+6) (by omega) (by omega)];exact ib h2


private theorem transRow {R q adr name inv op xs a} {s d:NatState} (ok:RowSource R q adr name inv op xs a s.mem)
    (keep:∀j,128≤j → j<q → d.mem j=s.mem j):RowSource R q adr name inv op xs a d.mem:=by
  refine {ok with entry:=?_,tree:=?_}
  · intro j;have lo:=ok.low;have hi:=ok.endRow;have small:=j.2
    exact (keep _ (by simp [rowAddress];omega) (by simp [rowAddress];omega)).trans (ok.entry j)
  · obtain ⟨row,t,decode⟩:=a;cases t with
    | none=>trivial
    | some t=>exact ⟨treeFrame _ ok.tree.1 keep,ok.tree.2⟩
private theorem transDirectory {R q ta tb name inv} {s d:NatState} (da db:ℕ) (xs ys:W) (rs:List Round)
    (ok:Directory R q ta tb name inv s.mem da db xs ys rs) (keep:∀j,128≤j → j<q → d.mem j=s.mem j):
    Directory R q ta tb name inv d.mem da db xs ys rs:=by
  induction rs generalizing da db xs ys with
  | nil=>
    obtain ⟨a,b⟩:=ok
    exact ⟨{a with stored:=(keep ta a.low a.high).trans a.stored},{b with stored:=(keep tb b.low b.high).trans b.stored}⟩
  | cons h t ih=>exact ⟨transRow ok.1 keep,transRow ok.2.1 keep,ih _ _ _ _ ok.2.2⟩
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
private theorem splitIndex (c : Catalog) (k i : ℕ) (h : i < border c k) :
    0<c.cuts.length ∧ i/spread k/c.cuts.length<c.edges.length ∧ i/spread k%c.cuts.length<c.cuts.length ∧ i%spread k<spread k := by
  let A:=c.edges.length;let B:=c.cuts.length;let D:=spread k
  have posD : 0<D := by unfold D spread;omega
  change i<A*B*D at h
  have posB : 0<B := by
    by_contra! e
    have eq:B=0:=by omega
    simp [eq] at h
  have row : i/D<A*B := (Nat.div_lt_iff_lt_mul posD).mpr h
  exact ⟨posB,(Nat.div_lt_iff_lt_mul posB).mpr row,Nat.mod_lt _ posB,Nat.mod_lt _ posD⟩
private theorem addresses (c : Catalog) (k lo hi a : ℕ) :
    a∈ReportingIntervals.nearby c.cuts c.edges k lo hi ↔ ∃i,i<count c k ∧ position c k lo hi i=a := by
  let A:=c.edges.length;let B:=c.cuts.length;let D:=spread k
  have posD : 0<D := by unfold D spread;omega
  simp only [ReportingIntervals.nearby,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨edge,edgeIn,cut,cutIn,d,off,rfl⟩|⟨d,off,rfl⟩)
    · obtain ⟨e,he,eqE⟩:=List.getElem_of_mem edgeIn
      obtain ⟨b,hb,eqB⟩:=List.getElem_of_mem cutIn
      let row:=e*B+b
      let i:=row*D+d
      have offD : d<D:=off
      have rowBound : row<A*B := by
        have u : e*B+b < (e+1)*B := by dsimp [B] at *;rw [Nat.succ_mul];omega
        exact u.trans_le (Nat.mul_le_mul_right _ (show e+1 ≤ A from he))
      have near : i<border c k := by
        change row*D+d < A*B*D
        exact (show row*D+d<(row+1)*D by rw [Nat.succ_mul];omega).trans_le (Nat.mul_le_mul_right D rowBound)
      have modD : i%D=d := by simp [i,Nat.add_mod, Nat.mod_eq_of_lt offD]
      have divD : i/D=row := by rw [show i=d+row*D by unfold i;omega,Nat.add_mul_div_right _ _ posD,Nat.div_eq_of_lt offD,Nat.zero_add]
      have posB : 0<B := by change b<B at hb;omega
      have modB : row%B=b := by simp [row,Nat.add_mod,Nat.mod_eq_of_lt (show b<B from hb)]
      have divB : row/B=e := by rw [show row=b+e*B by unfold row;omega,Nat.add_mul_div_right _ _ posB,Nat.div_eq_of_lt (show b<B from hb),Nat.zero_add]
      refine ⟨i,by unfold count;omega,?_⟩
      simp only [position,if_pos near];change lo+AnchorRect.searchLo (c.cuts[i/D%B]!) (c.edges[i/D/B]!) k+i%D=_
      rw [modD,divD,modB,divB,getElem!_pos c.cuts _ hb,getElem!_pos c.edges _ he,eqE,eqB]
    · refine ⟨border c k+d,by unfold count;omega,?_⟩
      rw [position,if_neg (by omega),Nat.add_sub_cancel_left]
  · rintro ⟨i,fit,rfl⟩
    by_cases inNear:i<border c k
    · obtain ⟨_,edgeFit,cutFit,offset⟩:=splitIndex c k i inNear
      exact Or.inl ⟨_,List.getElem_mem edgeFit,_,List.getElem_mem cutFit,i%spread k,offset,by simp [position,inNear,getElem!_pos c.cuts (i/spread k%c.cuts.length) cutFit,getElem!_pos c.edges (i/spread k/c.cuts.length) edgeFit]⟩
    · exact Or.inr ⟨i-border c k,by unfold count at fit;omega,by simp [position,inNear]⟩

private theorem seenAll (c : Catalog) (κ : QKind) (P T : List ℕ) (k lo hi : ℕ) :
    seen c κ P T k lo hi (count c k)=(ReportingIntervals.nearby c.cuts c.edges k lo hi).any (accept κ P T k lo hi) := by
  apply Bool.eq_iff_iff.mpr;simp only [seen,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,hi,ok⟩;exact ⟨_,(addresses ..).mpr ⟨i,hi,rfl⟩,ok⟩
  · rintro ⟨a,ha,ok⟩;obtain ⟨i,hi,rfl⟩:=(addresses ..).mp ha;exact ⟨_,hi,ok⟩
private theorem seenSucc (c : Catalog) (κ : QKind) (P T : List ℕ) (k lo hi i : ℕ) :
    seen c κ P T k lo hi (i+1)=(seen c κ P T k lo hi i || accept κ P T k lo hi (position c k lo hi i)) := by
  simp [seen,List.range_succ,List.any_append]
private theorem regSmall : ∀j∈NativeIntervalLookup.scratch,j<64 := by decide
private theorem Hreg {q : ℕ} {s d : NatState} (qlo:128 ≤ q) (f : frame q s d) (r : ℕ) (small:r<64) (clear:r∉NativeIntervalLookup.scratch) :
    d.mem r=s.mem r := f r clear ⟨.inl (by omega),.inl (by omega)⟩
private theorem Hlow {q : ℕ} {s d : NatState} (f : frame q s d) (j : ℕ) (big:128 ≤ j) (gap:outside q j) :
    d.mem j=s.mem j := f _ (fun h=>by have :=regSmall j h;omega) gap
private theorem Hset {s : NatState} {r : ℕ} (a : ℕ) (q : ℕ) (ok:r∈NativeIntervalLookup.scratch) : frame q s (s.put r a) :=
  fun j nr _=>keep _ _ _ _ (fun eq=>nr (eq ▸ ok))
private theorem Hput {s : NatState} (q j val : ℕ) (place : q+50 ≤ j ∧ j<q+54) : frame q s (s.put j val) :=
  fun z _ gap=>keep _ _ _ _ (by have :=gap.2;omega)
private theorem Hjoin {q s u d} (h : frame q s u) (f : frame q u d) : frame q s d :=
  fun j nr gap=>(f j nr gap).trans (h j nr gap)
private theorem Hrefl (q : ℕ) (s : NatState) : frame q s s := fun _ _ _=>rfl
private theorem contextKeep {a : Query} {R : ℕ} {s d : NatState} (valid:a.valid R) (ctx:Context a R s) (f : frame a.q s d) : Context a R d := by
  obtain ⟨fits,_⟩:=valid
  have large:=fits.floor
  have src (j : ℕ) (lo:128 ≤ j) (hi:j<a.q) := Hlow f j lo ⟨.inl (by omega),.inl (by omega)⟩
  have kreg (j : ℕ) (lo:j<64) (nr:j∉NativeIntervalLookup.scratch):d.mem j=s.mem j:=Hreg large f _ lo nr
  have arr (b : ℕ) (xs : List ℕ) (lo:128 ≤ b) (hi:b+xs.length ≤ a.q) (old:arrayAt b xs s.mem):arrayAt b xs d.mem :=
    fun j hj=>(src _ (by omega) (by omega)).trans (old j hj)
  obtain ⟨words,cuts,edges,seeds⟩:=ctx.values
  have root:=ctx.anchor
  refine ⟨⟨?_,arr _ _ fits.cutRange.1 fits.cutRange.2 cuts,arr _ _ fits.edgeRange.1 fits.edgeRange.2 edges,?_⟩,
    transDirectory _ _ _ _ _ ctx.roots src,
    ⟨(kreg _ (by decide) (by decide)).trans root.first,(kreg _ (by decide) (by decide)).trans root.second,(kreg _ (by decide) (by decide)).trans root.depth,
      (kreg _ (by decide) (by decide)).trans root.temp,(kreg _ (by decide) (by decide)).trans root.topA,(kreg _ (by decide) (by decide)).trans root.topB,
      (kreg _ (by decide) (by decide)).trans root.canEdit⟩⟩
  · intro j hj;have high : j<9:=hj
    exact (Hlow f _ (by omega) ⟨.inr (by omega),.inl (by omega)⟩).trans (words j hj)
  · intro j hj;have ran:=fits.seedRange;exact (src _ (by omega) (by omega)).trans (seeds j hj)

private theorem param {R : ℕ} {s : NatState} {a : Query} (valid : a.valid R) (ctx : Context a R s) (i : Fin 9) :
    V R s (get (40+i)) ((fields a.catalog a.k a.P.length a.T.length)[i.val]!) := by
  let c:=a.catalog;have fit:=valid.1;have low:=fit.floor;have room:=fit.upper
  have qr := regV (R:=R) s 37 a.q (by decide) (by omega) ctx.anchor.temp
  have pos:=plusV qr (litV _ (40+i.val) (by have :=i.isLt;omega))
  have data:=ctx.values.1 i.val (by change i.val<9;exact i.isLt)
  have length : i.val<(fields a.catalog a.k a.P.length a.T.length).length:=i.isLt
  have number : (fields a.catalog a.k a.P.length a.T.length)[i.val]! < R := by
    have vals:=fit.numbers;have cr:=fit.cutRange;have er:=fit.edgeRange;have sr:=fit.seedRange
    fin_cases i <;>simp [fields] <;>omega
  apply loadV pos (by omega) number
  rw [←Nat.add_assoc,getElem!_pos (fields a.catalog a.k a.P.length a.T.length) i.val length];exact data
private theorem cellV {R : ℕ} {s : NatState} {a : Query} (valid : a.valid R) (ctx : Context a R s) {i x : ℕ}
    (loc : i ≤ 53) (rd : s.mem (a.q+i)=x) (size : x<R) : V R s (get i) x := by
  have h:=valid.1.upper;have low:=valid.1.floor
  exact loadV (plusV (regV _ _ _ (by decide) (by omega) ctx.anchor.temp) (litV _ _ (by omega))) (by omega) size rd
private theorem storeCell {R : ℕ} {s : NatState} {a : Query} (valid : a.valid R) (ctx : Context a R s) {i x : ℕ} {e : Expr}
    (loc : i ≤ 53) (value : V R s e x) : BEval R (NativeApproximateStart.put i e) s 1 (s.put (a.q+i) x) := by
  have h:=valid.1.upper;have low:=valid.1.floor
  exact storeV (plusV (regV _ _ _ (by decide) (by omega) ctx.anchor.temp) (litV _ _ (by omega))) (by omega) value
private theorem mulV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a*b) (x*y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.mul l.2 r.2⟩
private theorem divV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a/b) (x/y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.div l.2 r.2⟩
private theorem modV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a%b) (x%y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.mod l.2 r.2⟩
private theorem boundsV {R : ℕ} {s : NatState} {a : Query} (valid : a.valid R) (ctx : Context a R s) :
    V R s deg (spread a.k) ∧ V R s splitEnd (border a.catalog a.k) ∧ V R s stopAt (count a.catalog a.k) := by
  have low:=valid.1.floor;have high:=valid.1.upper
  have k : V R s (get 40) a.k:=param valid ctx 0
  have ticks : V R s deg (spread a.k):=plusV (mulV (litV _ 4 (by omega)) k) (litV _ 1 (by omega))
  have cu : V R s (get 44) a.catalog.cuts.length:=param valid ctx 4
  have ed : V R s (get 46) a.catalog.edges.length:=param valid ctx 6
  have mid:=mulV (mulV ed cu) ticks
  exact ⟨ticks,mid,plusV mid (plusV (mulV (litV _ 2 (by omega)) k) (litV _ 1 (by omega)))⟩
private def Record (a : Query) (s : NatState) (i : ℕ) (flag : Bool) :=
  s.mem (a.q+50)=a.lo ∧ s.mem (a.q+51)=a.hi ∧ s.mem (a.q+52)=i ∧ s.mem (a.q+53)=(if flag then 1 else 0)
private theorem recSame {a s d i b} (r : Record a s i b) (same : ∀z,50 ≤ z → z ≤ 53 → d.mem (a.q+z)=s.mem (a.q+z)) : Record a d i b :=
  ⟨(same _ (by decide) (by decide)).trans r.1,(same _ (by decide) (by decide)).trans r.2.1,(same _ (by decide) (by decide)).trans r.2.2.1,
    (same _ (by decide) (by decide)).trans r.2.2.2⟩
private theorem regRecord {a s i b} (r : Record a s i b) (low : 128 ≤ a.q) (j v : ℕ) (small : j<64) :
    Record a (s.put j v) i b := recSame r (fun z hz _=>keep _ _ _ _ (by omega))
private theorem selectRun {a : Query} {R i : ℕ} {s : NatState} {flag : Bool} (valid:a.valid R) (ctx:Context a R s)
    (rec:Record a s i flag) (hi:i<count a.catalog a.k) :
    ∃ n d, n ≤ 3 ∧ BEval R selectPos s n d ∧ d.mem 20=position a.catalog a.k a.lo a.hi i ∧
      Record a d i flag ∧ frame a.q s d ∧ d.input=s.input ∧ d.output=s.output := by
  let c:=a.catalog
  have fit:=valid.1;have low:=fit.floor;have room:=fit.upper
  have ib:=hi.trans fit.extent
  have ix : V R s index i :=cellV valid ctx (by decide : 52 ≤ 53) rec.2.2.1 ib
  obtain ⟨de,mid,_⟩:=boundsV valid ctx
  by_cases near:i<border c a.k
  · obtain ⟨_,ei,ci,_⟩:=splitIndex c a.k i near
    let row:=i/spread a.k
    let u:=s.put 19 row
    have fu : frame a.q s u:=Hset _ _ (by decide)
    have cu:=contextKeep valid ctx fu
    have ru:=regRecord rec low 19 row (by decide)
    have vr:=regV (R:=R) u 19 row (by decide) ((Nat.div_le_self ..).trans_lt ib) (by simp [u,NatState.put])
    have cutN : V R u (get 44) c.cuts.length:=param valid cu 4
    have cb : V R u (get 43) c.cutBase:=param valid cu 3
    have eb : V R u (get 45) c.edgeBase:=param valid cu 5
    have cutWord : V R u NativeIntervalLookup.cut c.cuts[row%c.cuts.length] := loadV (plusV cb (modV vr cutN))
      ((fit.cutRange.1).trans (Nat.le_add_right ..)) (fit.cutValues _ (List.getElem_mem ci)) (cu.values.2.1 _ ci)
    have edgeWord : V R u edge c.edges[row/c.cuts.length] := loadV (plusV eb (divV vr cutN))
      ((fit.edgeRange.1).trans (Nat.le_add_right ..)) (fit.edgeValues _ (List.getElem_mem ei)) (cu.values.2.2.1 _ ei)
    have vk : V R u (get 40) a.k:=param valid cu 0
    have vlo:=cellV valid cu (by decide : 50 ≤ 53) ru.1 fit.numbers.2.2.2.1
    have vi:=cellV valid cu (by decide : 52 ≤ 53) ru.2.2.1 ib
    have word:=plusV (plusV vlo (minusV edgeWord (plusV cutWord vk))) (modV vi (boundsV valid cu).1)
    let p:=position c a.k a.lo a.hi i
    have eqp:a.lo+(c.edges[row/c.cuts.length]-(c.cuts[row%c.cuts.length]+a.k))+i%spread a.k=p := by
      simp only [p,position,if_pos near];rw [getElem!_pos c.cuts (row%c.cuts.length) ci,getElem!_pos c.edges (row/c.cuts.length) ei];rfl
    let d:=u.put 20 p
    have ev:BEval R (.set 20 (get 50+(edge-(NativeIntervalLookup.cut+get 40))+index%deg)) u 1 d:=by unfold d;rw [←eqp];exact setV word
    refine ⟨3,d,by decide,.yes ⟨ix.1,mid.1⟩ (by rw [ix.2,mid.2];exact near) (.seq (setV (divV ix de)) ev),
      by simp [d,NatState.put,p,c],regRecord ru low 20 p (by decide),Hjoin fu (Hset _ _ (by decide)),rfl,rfl⟩
  · have vh:=cellV valid ctx (by decide : 51 ≤ 53) rec.2.1 fit.numbers.2.2.2.2
    have vk : V R s (get 40) a.k:=param valid ctx 0
    have word:=plusV (minusV vh (mulV (litV _ 2 (by omega)) vk)) (minusV ix mid)
    let p:=a.hi-2*a.k+(i-border c a.k)
    let d:=s.put 20 p
    exact ⟨2,d,by decide,.no ⟨ix.1,mid.1⟩ (by rw [ix.2,mid.2];exact Nat.le_of_not_gt near) (setV word),
      by simp [d,NatState.put,p,position,show ¬i<border a.catalog a.k from near,c],regRecord rec low 20 p (by decide),Hset _ _ (by decide),rfl,rfl⟩
private def AnswerRecord (a : Query) (s d : NatState) (i : ℕ) (b : Bool) :=
  Record a d i b ∧ frame a.q s d ∧ d.input=s.input ∧ d.output=s.output
private theorem callRun {a : Query} {R i p : ℕ} {s : NatState} {flag : Bool} (valid:a.valid R) (ctx:Context a R s)
    (rec:Record a s i flag) (start:s.mem 20=p) (pb:p<R) :
    ∃ n d, n ≤ NativeApproximateStart.work a.P.length a.k a.rows a.edit+10 ∧ BEval R NativeIntervalLookup.call s n d ∧
      AnswerRecord a s d i (flag || NativeDirectCandidate.verdict a.kind a.P a.T a.k p) := by
  let u:=s.put 60 a.k
  let v:=u.put 62 a.P.length
  let t:=v.put 63 a.T.length
  have fit:=valid.1;have low:=fit.floor;have room:=fit.upper
  have fu : frame a.q s u:=Hset _ _ (by decide)
  have fv : frame a.q u v:=Hset _ _ (by decide)
  have ft : frame a.q v t:=Hset _ _ (by decide)
  have cu:=contextKeep valid ctx fu
  have cv:=contextKeep valid cu fv
  have ct:=contextKeep valid cv ft
  have fs:=Hjoin fu (Hjoin fv ft)
  have rt:=regRecord (regRecord (regRecord rec low 60 a.k (by decide)) low 62 a.P.length (by decide)) low 63 a.T.length (by decide)
  have params : BEval R (cmds [.set 60 (get 40),.set 62 (get 41),.set 63 (get 42)]) s 3 t :=
    .seq (setV (param valid ctx 0)) (.seq (setV (param valid cu 1)) (.seq (setV (param valid cv 2)) (.skip _)))
  have args:NativeDirectCandidate.args t p a.P.length a.T.length a.k := by
    simpa [NativeDirectCandidate.args,t,v,u,NatState.put] using start
  obtain ⟨steps,w,budget,ev,bit,inp,out,keepW⟩:=native_test_single_interval_start.1 R a.q a.da a.db a.ta a.tb a.k p a.name a.inv a.P a.T a.rows a.kind t
    low (by omega) valid.2.1 valid.2.2.1 valid.2.2.2.1 fit.numbers.1 pb fit.numbers.2.1 fit.numbers.2.2.1 valid.2.2.2.2 ct.roots ct.anchor args
  have fw : frame a.q t w := by
    intro j clear range
    exact keepW j (fun h=>clear (Finset.mem_union_left _ h)) (fun eq=>clear (eq ▸ (by decide : 22∈NativeIntervalLookup.scratch))) range.1
  have rw' := recSame rt (d:=w) (fun z hz hZ=>keepW _ (fun h=>by have :=regSmall _ (Finset.mem_union_left _ h);omega) (by omega) (.inr (by omega)))
  have cw:=contextKeep valid ct fw
  let yes:=NativeDirectCandidate.verdict a.kind a.P a.T a.k p
  let num:=if yes then 1 else 0
  have val:=regV (R:=R) w 22 num (by decide) (by unfold num;split <;>omega) bit
  have zero : V R w 0 0 :=litV (R:=R) w 0 (by omega)
  cases eq:yes with
  | false =>
    have off:num=0:=by simp [num,eq]
    refine ⟨_,w,by dsimp [Query.edit] at *;omega,.seq params (.seq ev (.no ⟨zero.1,val.1⟩ (by rw [zero.2,val.2,off]) (.skip _))),?_,Hjoin fs fw,inp,out⟩
    change Record a w i (flag || yes);simpa [eq] using rw'
  | true =>
    have on_:num=1:=by simp [num,eq]
    let d:=w.put (a.q+53) 1
    have write : BEval R (NativeApproximateStart.put 53 1) w 1 d:=storeCell valid cw (by decide) (litV _ 1 (by omega))
    refine ⟨_,d,by dsimp [Query.edit] at *;omega,.seq params (.seq ev (.yes ⟨zero.1,val.1⟩ (by rw [zero.2,val.2,on_];decide) write)),?_,Hjoin fs (Hjoin fw (Hput _ _ _ ⟨by omega,by omega⟩)),inp,out⟩
    change Record a d i (flag || yes)
    refine ⟨(keep _ _ _ _ (by omega)).trans rw'.1,(keep _ _ _ _ (by omega)).trans rw'.2.1,(keep _ _ _ _ (by omega)).trans rw'.2.2.1,?_⟩
    simp [d,NatState.put,eq]
private theorem considerRun {a : Query} {R i p : ℕ} {s : NatState} {flag : Bool} (valid:a.valid R) (ctx:Context a R s)
    (rec:Record a s i flag) (start:s.mem 20=p) (pb:p<R) :
    ∃ n d, n ≤ NativeApproximateStart.work a.P.length a.k a.rows a.edit+12 ∧ BEval R consider s n d ∧
      AnswerRecord a s d i (flag || accept a.kind a.P a.T a.k a.lo a.hi p) := by
  have fit:=valid.1
  have val:=regV (R:=R) s 20 p (by decide) pb start
  have vl:=cellV valid ctx (by decide : 50 ≤ 53) rec.1 fit.numbers.2.2.2.1
  have vh:=cellV valid ctx (by decide : 51 ≤ 53) rec.2.1 fit.numbers.2.2.2.2
  by_cases left:p<a.lo
  · exact ⟨1,s,by omega,.yes ⟨val.1,vl.1⟩ (by rw [val.2,vl.2];exact left) (.skip _),
      by simpa [accept,show ¬a.lo ≤ p by omega] using rec,Hrefl _ _,rfl,rfl⟩
  · have skipL:(get 50).eval s.mem ≤ (reg 20).eval s.mem:=by rw [vl.2,val.2];omega
    by_cases right:a.hi<p
    · exact ⟨2,s,by omega,.no ⟨val.1,vl.1⟩ skipL (.yes ⟨vh.1,val.1⟩ (by rw [vh.2,val.2];exact right) (.skip _)),
        by simpa [accept,show ¬p ≤ a.hi by omega] using rec,Hrefl _ _,rfl,rfl⟩
    · obtain ⟨n,d,work,ev,r⟩:=callRun valid ctx rec start pb
      exact ⟨_,d,by omega,.no ⟨val.1,vl.1⟩ skipL (.no ⟨vh.1,val.1⟩ (by rw [vh.2,val.2];omega) ev),
        by simpa [accept,show a.lo ≤ p by omega,show p ≤ a.hi by omega] using r⟩
private abbrev flagAt (a : Query) (i : ℕ) := seen a.catalog a.kind a.P a.T a.k a.lo a.hi i
private abbrev unitCost (a : Query) := NativeApproximateStart.work a.P.length a.k a.rows a.edit+18
private theorem stepRun {a : Query} {R i : ℕ} {s : NatState} (valid:a.valid R) (ctx:Context a R s)
    (rec:Record a s i (flagAt a i)) (hi:i<count a.catalog a.k) :
    ∃ n d, n+1 ≤ unitCost a ∧ BEval R NativeIntervalLookup.step s n d ∧ AnswerRecord a s d (i+1) (flagAt a (i+1)) := by
  obtain ⟨ns,u,bs,ev,ptr,ru,fu,iu,ou⟩:=selectRun valid ctx rec hi
  have cu:=contextKeep valid ctx fu
  obtain ⟨nc,v,bc,ec,rv,fv,iv,ov⟩:=considerRun valid cu ru ptr (valid.1.starts _ hi)
  have cv:=contextKeep valid cu fv
  have ix:=cellV valid cv (by decide : 52 ≤ 53) rv.2.2.1 (hi.trans valid.1.extent)
  have upper:=valid.1.upper
  let d:=v.put (a.q+52) (i+1)
  have inc : BEval R (NativeApproximateStart.put 52 (index+1)) v 1 d:=storeCell valid cv (by decide) (plusV ix (litV _ 1 (by omega)))
  refine ⟨_,d,by unfold unitCost;omega,.seq ev (.seq ec inc),?_,Hjoin fu (Hjoin fv (Hput _ _ _ ⟨by omega,by omega⟩)),iv.trans iu,ov.trans ou⟩
  refine ⟨(keep _ _ _ _ (by omega)).trans rv.1,(keep _ _ _ _ (by omega)).trans rv.2.1,by simp [d,NatState.put],?_⟩
  rw [keep v _ _ _ (by omega : a.q+53≠a.q+52),flagAt,seenSucc];exact rv.2.2.2
private theorem loopRun {a : Query} {R : ℕ} (valid:a.valid R) (rest i : ℕ) (s : NatState) (ctx:Context a R s)
    (rec:Record a s i (flagAt a i)) (len:i+rest=count a.catalog a.k) :
    ∃ n d, n ≤ rest*unitCost a+1 ∧ BEval R NativeIntervalLookup.loop s n d ∧
      AnswerRecord a s d (count a.catalog a.k) (flagAt a (count a.catalog a.k)) := by
  have vi : V R s index i :=cellV valid ctx (by decide : 52 ≤ 53) rec.2.2.1 (by have :=valid.1.extent;omega)
  have vn:=(boundsV valid ctx).2.2
  induction rest generalizing s i with
  | zero =>
    simp only [Nat.add_zero] at len;subst i
    exact ⟨1,s,by simp,.stop ⟨vi.1,vn.1⟩ (by rw [vi.2,vn.2]),rec,Hrefl _ _,rfl,rfl⟩
  | succ rest ih =>
    have lt:i<count a.catalog a.k:=by omega
    obtain ⟨ns,u,bs,ev,ru,fu,iu,ou⟩:=stepRun valid ctx rec lt
    have cu:=contextKeep valid ctx fu
    obtain ⟨nt,d,bt,tail_,rd,fd,id_,od⟩:=ih (i+1) u cu ru (by omega)
      (cellV valid cu (by decide : 52 ≤ 53) ru.2.2.1 (by have :=valid.1.extent;omega)) (boundsV valid cu).2.2
    exact ⟨_,d,by rw [Nat.succ_mul];omega,.more ⟨vi.1,vn.1⟩ (by rw [vi.2,vn.2];exact lt) ev tail_,rd,Hjoin fu fd,id_.trans iu,od.trans ou⟩
private theorem searchRun {a : Query} {R : ℕ} {s : NatState} (valid:a.valid R) (ctx:Context a R s)
    (lo:s.mem (a.q+50)=a.lo) (hi:s.mem (a.q+51)=a.hi) :
    ∃ n d, n ≤ count a.catalog a.k*unitCost a+4 ∧ BEval R localSearch s n d ∧
      d.mem 22=(if flagAt a (count a.catalog a.k) then 1 else 0) ∧ frame a.q s d ∧ d.input=s.input ∧ d.output=s.output := by
  have up:=valid.1.upper
  let u:=s.put (a.q+52) 0
  let v:=u.put (a.q+53) 0
  have fu : frame a.q s u:=Hput _ _ _ ⟨by omega,by omega⟩
  have fv : frame a.q u v:=Hput _ _ _ ⟨by omega,by omega⟩
  have cu:=contextKeep valid ctx fu
  have cv:=contextKeep valid cu fv
  have init : BEval R (stores [(52,0),(53,0)]) s 2 v :=
    .seq (storeCell valid ctx (by decide) (litV _ 0 (by omega))) (.seq (storeCell valid cu (by decide) (litV _ 0 (by omega))) (.skip _))
  have initialized : Record a v 0 (flagAt a 0) := by
    refine ⟨(keep u _ _ _ (by omega)).trans ((keep s _ _ _ (by omega)).trans lo),(keep u _ _ _ (by omega)).trans ((keep s _ _ _ (by omega)).trans hi),?_,?_⟩
    · rw [keep u _ _ _ (by omega : a.q+52≠a.q+53)];simp [u,NatState.put]
    · simp [v,NatState.put,flagAt,seen]
  obtain ⟨n,t,b,run,r,ft,it,ot⟩:=loopRun valid _ 0 v cv initialized (Nat.zero_add _)
  have ct:=contextKeep valid cv ft
  let answer:=if flagAt a (count a.catalog a.k) then 1 else 0
  have val:=cellV valid ct (by decide : 53 ≤ 53) r.2.2.2 (by change answer<R;unfold answer;split <;>omega)
  let d:=t.put 22 answer
  exact ⟨_,d,by omega,.seq init (.seq run (setV val)),by simp [d,NatState.put,answer],Hjoin fu (Hjoin fv (Hjoin ft (Hset _ _ (by decide)))),it,ot⟩
private theorem prepare {a : Query} {R : ℕ} {s : NatState} (valid:a.valid R) (ctx:Context a R s)
    (lo:s.mem 50=a.lo) (hi:s.mem 51=a.hi) :
    ∃d,BEval R NativeIntervalLookup.prep s 4 d ∧ NativeSeedProbe.Ready a.catalog.seedBase a.lo a.hi a.catalog.seeds d ∧
      d.mem (a.q+50)=a.lo ∧ d.mem (a.q+51)=a.hi ∧ frame a.q s d ∧ d.input=s.input ∧ d.output=s.output := by
  have floor:=valid.1.floor
  let u:=s.put (a.q+50) a.lo
  let v:=u.put (a.q+51) a.hi
  let t:=v.put 48 a.catalog.seedBase
  let d:=t.put 49 a.catalog.seeds.size
  have fu : frame a.q s u:=Hput _ _ _ ⟨by omega,by omega⟩
  have fv : frame a.q u v:=Hput _ _ _ ⟨by omega,by omega⟩
  have ft : frame a.q v t:=Hset _ _ (by decide)
  have fd : frame a.q t d:=Hset _ _ (by decide)
  have cu:=contextKeep valid ctx fu
  have cv:=contextKeep valid cu fv
  have ct:=contextKeep valid cv ft
  have cd:=contextKeep valid ct fd
  have fr:=Hjoin fu (Hjoin fv (Hjoin ft fd))
  have vl:=regV (R:=R) s 50 a.lo (by decide) valid.1.numbers.2.2.2.1 lo
  have vh:=regV (R:=R) u 51 a.hi (by decide) valid.1.numbers.2.2.2.2 ((keep _ _ _ _ (by omega)).trans hi)
  refine ⟨d,.seq (storeCell valid ctx (by decide) vl) (.seq (storeCell valid cu (by decide) vh) (.seq (setV (param valid cv 7)) (.seq (setV (param valid ct 8)) (.skip _)))),?_,?_,?_,fr,rfl,rfl⟩
  · exact ⟨by simp [d,t,NatState.put],by simp [d,NatState.put],by simpa [d,t,v,u,NatState.put,Function.update_of_ne (by omega : 50≠a.q+51),Function.update_of_ne (by omega : 50≠a.q+50)] using lo,by simpa [d,t,v,u,NatState.put,Function.update_of_ne (by omega : 51≠a.q+51),Function.update_of_ne (by omega : 51≠a.q+50)] using hi,cd.values.2.2.2⟩
  · change ((v.put 48 a.catalog.seedBase).put 49 a.catalog.seeds.size).mem (a.q+50)=_
    rw [keep _ _ _ _ (by omega),keep _ _ _ _ (by omega),keep u _ _ _ (by omega)];simp [u,NatState.put]
  · change ((v.put 48 a.catalog.seedBase).put 49 a.catalog.seeds.size).mem (a.q+51)=_
    rw [keep _ _ _ _ (by omega),keep _ _ _ _ (by omega)];simp [v,NatState.put]
private theorem indexedLookup : IndexedLookupSpec := by
  intro a ops names pi ti hp ht
  have eq:=native_test_single_interval_start.2.1 ops a.P a.T names hp ht a.kind a.k
  simp only [ReportingIntervals.checkEdges,Query.answer,pi,ti,eq];rfl
private theorem withRoom : NativeIntervalLookup.program.room := by
  have inner:=native_test_single_interval_start.2.2
  have seed : NativeSeedProbe.program.room := by
    dsimp only [NativeSeedProbe.program,NativeSeedProbe.last,NativeTerminalBisect.seek,NativeTerminalBisect.step,NativeTerminalBisect.choose,NativeTerminalBisect.upper,NativeSeedProbe.compareMid,NativeSeedProbe.key,cmds,Cmd.room,Expr.need]
    repeat' first | apply And.intro | trivial | decide
  dsimp only [NativeIntervalLookup.program,NativeIntervalLookup.prep,NativeIntervalLookup.localSearch,NativeIntervalLookup.loop,NativeIntervalLookup.step,NativeIntervalLookup.consider,NativeIntervalLookup.call,
    NativeIntervalLookup.selectPos,edge,NativeIntervalLookup.cut,index,deg,stopAt,splitEnd,cmds,stores,NativeApproximateStart.put,NativeApproximateStart.get,addr,Cmd.room,Expr.need]
  repeat' first | exact inner | exact seed | apply And.intro | trivial | decide
private theorem nativeLookup : LookupSpec := by
  intro σ a s valid ctx lo hi
  have fit:=valid.1;have low:=fit.floor;have up:=fit.upper
  obtain ⟨u,prep,ready,l,uhi,fu,iu,ou⟩:=prepare valid ctx lo hi
  have cu:=contextKeep valid ctx fu
  have sb:=fit.seedRange
  have vals (i : ℕ) (h:i<a.catalog.seeds.size) : a.catalog.seeds[i]<cap σ:=fit.seedValues _ (by simpa using Array.getElem_mem h)
  obtain ⟨n,t,seed,cost,len,bit,it,ot,save,_⟩:=native_interval_seed_probe σ _ a.lo a.hi a.catalog.seeds u sb.1 (by omega) fit.numbers.2.2.2.1 fit.numbers.2.2.2.2 vals ready
  have ft : frame a.q u t := by
    intro j clear _;apply save;intro bad
    rcases bad with h|h|h|h|h <;>subst j <;>exact clear (by decide)
  have ct:=contextKeep valid cu ft
  have right (j : ℕ) (h : 128 ≤ j) : t.mem j=u.mem j := save j (by unfold NativeSeedProbe.scratch;omega)
  let ans:=(ReportingIntervals.seedProbe a.catalog.seeds a.lo a.hi).1
  let value:=if ans then 1 else 0
  have v:=regV (R:=cap σ) t 22 value (by decide) (by unfold value;split <;>omega) bit
  have z : V (cap σ) t 0 0:=litV _ 0 (by omega)
  suffices completed:∃ j d,j ≤ a.work ∧ BEval (cap σ) NativeIntervalLookup.program s j d ∧ d.mem 22=(if a.answer then 1 else 0) ∧ frame a.q s d ∧ d.input=s.input ∧ d.output=s.output by
    obtain ⟨j,d,b,ev,res,f,ii,oo⟩:=completed
    refine ⟨j,d,b,ev,res,contextKeep valid ctx f,f,ii,oo,?_⟩
    intro w pc st P ω wide entry code start
    obtain ⟨ticks,mx,exit_,fin,inside,resources⟩:=native_command_link _ withRoom σ w wide s d j ev P ω pc st entry code start
    exact ⟨ticks,mx,exit_,fin,fun i hi=>(inside i hi).2.2,resources⟩
  cases eq:ans with
  | true =>
    have on_:value=1:=by simp [value,eq]
    refine ⟨_,t,?_,.seq prep (.seq seed (.yes ⟨z.1,v.1⟩ (by rw [z.2,v.2,on_];decide) (.skip _))),?_,Hjoin fu ft,it.trans iu,ot.trans ou⟩
    · unfold Query.work;omega
    · change t.mem 22=(if ans || _ then 1 else 0);change t.mem 22=value at bit;simpa [eq] using bit.trans on_
  | false =>
    have off:value=0:=by simp [value,eq]
    obtain ⟨m,d,b,ev,res,fd,id_,od⟩:=searchRun valid ct ((right _ (by omega)).trans l) ((right _ (by omega)).trans uhi)
    refine ⟨_,d,?_,.seq prep (.seq seed (.no ⟨z.1,v.1⟩ (by rw [v.2,z.2,off]) ev)),?_,Hjoin fu (Hjoin ft fd),id_.trans (it.trans iu),od.trans (ot.trans ou)⟩
    · unfold Query.work;change m ≤ count a.catalog a.k*(NativeApproximateStart.work a.P.length a.k a.rows a.edit+18)+4 at b;omega
    · change d.mem 22=(if ans || _ then 1 else 0);simpa only [flagAt,seenAll,eq,Bool.false_or] using res
theorem solution : LookupSpec ∧ IndexedLookupSpec ∧ NativeIntervalLookup.program.room := by
  exact ⟨nativeLookup,indexedLookup,withRoom⟩
