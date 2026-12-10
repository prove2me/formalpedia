-- Prove2me | solution 1 for DynApproxIdx.Main.native_multi_piece_catalog_comparison
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T08:07:09.426759+00:00
-- url     : https://prove2.me/submissions/2c66dcd5-91de-4c39-9a52-ee4edea1b9c9

import Theorems.hex_dc.hex_6c.Thm_DynApproxIdx_Main_native_persistent_bounded_lce
import Theorems.hex_db.hex_38.Thm_DynApproxIdx_Main_native_persistent_bounded_lcs
import Theorems.hex_de.hex_30.Thm_DynApproxIdx_Main_native_raw_symbol_at_ordinal
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_73.hex_e3.Thm_DynApproxIdx_Main_native_catalog_cursor_step
import Definitions.hex_a1.hex_02.Def_DynApproxIdx_Main_CatalogComparisonTrace
open DynApproxIdx.Main DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeAnchorKeyCompare
open DynApproxIdx.Main.TerminalPrefixSearch
open DynApproxIdx.Main.CatalogComparisonTrace
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLetterIngress DynApproxIdx.Main.NativeOrderedLookup DynApproxIdx.Main.NumericParsePass DynApproxIdx.Main.NativeNumericFormation DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeLiteralSliceEqual
open DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeCatalogProbes DynApproxIdx.Main.NativeFragmentSplit DynApproxIdx.Main.NativeFragmentEndpoint DynApproxIdx.Main.NativeContextRead DynApproxIdx.Main.NativeParseInfo DynApproxIdx.Main.FixedScaleController

open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRopePrefix
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem lcpBound (a b:List ℕ):lcp a b ≤ min a.length b.length:=by
  induction a generalizing b with
  | nil=>simp [lcp]
  | cons x xs ih=>cases b with
    | nil=>simp [lcp]
    | cons y ys=>by_cases eq:x=y <;>simp [lcp,eq]<;>have:=ih ys <;>omega
private theorem dropCommon (a b:List ℕ) (n:ℕ) (ok:n ≤ lcp a b) :
    lcp a b=n+lcp (a.drop n) (b.drop n) ∧ keyCmp a b=keyCmp (a.drop n) (b.drop n):=by
  induction n generalizing a b with
  | zero=>simp
  | succ n ih=>
    cases a with
    | nil=>simp [lcp] at ok
    | cons x xs=>cases b with
      | nil=>simp [lcp] at ok
      | cons y ys=>
        by_cases eq:x=y
        · subst y;simp [lcp] at ok
          obtain ⟨len,cmp⟩:=ih xs ys (by omega)
          constructor
          · simp [lcp];omega
          · simpa [keyCmp,GreedyPrefix.strip] using cmp
        · simp [lcp,eq] at ok
private theorem carry (a b x y:List ℕ) : lcp a b ≤ lcp (a++x) (b++y):=by
  induction a generalizing b with
  | nil=>simp [lcp]
  | cons c cs ih=>
    cases b with
    | nil=>simp [lcp]
    | cons d ds=>by_cases eq:c=d <;>simp [lcp,eq,ih]
private theorem mismatch (a b x y:List ℕ) (ne:lcp a b < min a.length b.length):
    lcp (a++x) (b++y)=lcp a b ∧ keyCmp (a++x) (b++y)=keyCmp a b:=by
  induction a generalizing b with
  | nil=>simp [lcp] at ne
  | cons c cs ih=>cases b with
    | nil=>simp [lcp] at ne
    | cons d ds=>
      by_cases eq:c=d
      · subst d
        have h:lcp cs ds < min cs.length ds.length:=by simpa [lcp,Nat.add_comm 1] using ne
        obtain ⟨same,cmp⟩:=ih ds h
        constructor
        · simp [lcp,same]
        · simpa [keyCmp,GreedyPrefix.strip] using cmp
      · simp [keyCmp,lcp,GreedyPrefix.strip,eq]
private theorem scanStep (strict:Bool) (a b x y:List ℕ) :
    let d:=lcp a b
    let m:=min a.length b.length
    (d < m → lcp (a++x) (b++y)=d ∧ testKey strict (a++x) (b++y)=testKey strict a b) ∧
    (¬d < m → d=m ∧ lcp (a++x) (b++y)=m+lcp ((a.drop m)++x) ((b.drop m)++y) ∧
      testKey strict (a++x) (b++y)=testKey strict ((a.drop m)++x) ((b.drop m)++y)) := by
  intro d m
  constructor
  · intro cut
    obtain ⟨len,cmp⟩:=mismatch a b x y cut
    exact ⟨len,by unfold testKey;rw [cmp]⟩
  · intro passed
    have le:d ≤ m:=lcpBound a b
    have eq:d=m:=by omega
    obtain ⟨l,c⟩:=dropCommon (a++x) (b++y) m (eq ▸ carry a b x y)
    have da:(a++x).drop m=(a.drop m)++x:=by rw [List.drop_append,show m-a.length=0 by dsimp [m];omega,List.drop_zero]
    have db:(b++y).drop m=(b.drop m)++y:=by rw [List.drop_append,show m-b.length=0 by dsimp [m];omega,List.drop_zero]
    rw [da,db] at l c
    exact ⟨eq,l,by unfold testKey;rw [c]⟩
private theorem afterText (a:List ℕ) (as:Chunks) (d:ℕ):
    (after a as d).flatten=a.drop d++as.flatten:=by
  by_cases h:d<a.length
  · simp [after,h]
  · have eq:a.drop d=[]:=List.drop_eq_nil_iff.mpr (by omega)
    simp [after,h,eq]
private theorem afterCount (a b:List ℕ) (as bs:Chunks) (d:ℕ) (full:d=min a.length b.length):
    (after a as d).length+(after b bs d).length < (a::as).length+(b::bs).length:=by
  unfold after
  split <;>split <;>simp <;>omega
private theorem buildTrace (strict:Bool) (fuel:ℕ) (xs ys:Chunks) (enough:xs.length+ys.length ≤ fuel):
    ∃n,n ≤ xs.length+ys.length ∧ Trace strict xs ys (lcp xs.flatten ys.flatten) (testKey strict xs.flatten ys.flatten) n:=by
  cases xs with
  | nil=>exact ⟨0,by omega,by simpa [testKey,keyCmp,GreedyPrefix.strip,lcp] using Trace.left (strict:=strict) ys⟩
  | cons a as=>
    cases ys with
    | nil=>
      have t:=Trace.right (strict:=strict) a as
      have empty (l:List ℕ):lcp l []=0 ∧ testKey strict l []=(if l.isEmpty then !strict else false):=by
        cases l <;>simp [lcp,testKey,keyCmp,GreedyPrefix.strip]
      obtain ⟨len,bit⟩:=empty (a::as).flatten
      exact ⟨0,by omega,by rw [List.flatten_nil,len,bit];exact t⟩
    | cons b bs=>
      let d:=lcp a b
      obtain ⟨clash,advance_⟩:=scanStep strict a b as.flatten bs.flatten
      by_cases early:d < min a.length b.length
      · obtain ⟨hx,hy⟩:=clash early
        exact ⟨1,by simp;omega,by simpa only [List.flatten_cons,hx,hy] using Trace.mismatch (strict:=strict) a b as bs d rfl early⟩
      · obtain ⟨full,common,cmp⟩:=advance_ early
        have less:=afterCount a b as bs d full
        cases fuel with
        | zero=>omega
        | succ f=>
          obtain ⟨n,bound,t⟩:=buildTrace strict f (after a as d) (after b bs d) (by omega)
          have path:=Trace.step a b as bs d _ _ n rfl full t
          refine ⟨n+1,by omega,?_⟩
          simpa only [List.flatten_cons,common,cmp,←full,afterText] using path
termination_by fuel
private def tailPieces (words:Chunks) (off:ℕ):Chunks:=match words with
  | []=>[]
  | a::as=>a.drop off::as
private def lane (words:Chunks) (i off:ℕ):Chunks:=tailPieces (words.drop i) off
private def offsetOK (words:Chunks) (i off:ℕ):Prop:=match words[i]? with
  | none=>off=0
  | some a=>off ≤ a.length
private theorem laneLength (words:Chunks) (i off:ℕ):(lane words i off).length=words.length-i:=by
  simp only [lane]
  cases eq:words.drop i with
  | nil=>have:=congrArg List.length eq;simpa [tailPieces] using this.symm
  | cons a as=>have:=congrArg List.length eq;simpa [tailPieces] using this.symm
private theorem laneHead {words:Chunks} {i off:ℕ} {a:List ℕ} {as:Chunks} (h:lane words i off=a::as):
    ∃src,words[i]?=some src ∧ a=src.drop off ∧ words.drop (i+1)=as:=by
  unfold lane at h
  cases eq:words.drop i with
  | nil=>rw [eq] at h;cases h
  | cons v vs=>
    rw [eq] at h
    change v.drop off::vs=a::as at h
    obtain ⟨eqv,eqs⟩:=List.cons.inj h
    have gh:(words.drop i)[0]?=some v:=by simp [eq]
    have gt:(words.drop i).drop 1=vs:=by simp [eq]
    exact ⟨v,by simpa using gh,eqv.symm,by simpa [List.drop_drop,eqs] using gt⟩
private theorem laneDrop {words:Chunks} {i off d:ℕ} {a:List ℕ} {as:Chunks}
    (h:lane words i off=a::as) (le:d ≤ a.length):
    let ix:=if d<a.length then i else i+1
    let skip:=if d<a.length then off+d else 0
    lane words ix skip=after a as d ∧ offsetOK words ix skip:=by
  obtain ⟨src,head_,cur,tail_⟩:=laneHead h
  have shape:words.drop i=src::as:=by
    cases eq:words.drop i with
    | nil=>simp [lane,eq,tailPieces] at h
    | cons v vs=>
      have hv:(words.drop i)[0]?=some v:=by simp [eq]
      have hv':words[i]?=some v:=by simpa using hv
      have hvs:(words.drop i).drop 1=vs:=by simp [eq]
      have hvs':words.drop (i+1)=vs:=by simpa [List.drop_drop] using hvs
      rw [head_] at hv';rw [tail_] at hvs';simp_all
  dsimp only []
  by_cases cut:d<a.length
  · simp only [after,cut,if_true]
    simp only [lane,shape,tailPieces,offsetOK,head_,cur,List.drop_drop,List.cons.injEq,true_and,and_true]
    have sz:=congrArg List.length cur
    simp only [List.length_drop] at sz;omega
  · simp only [cut,if_false,lane,tail_,after]
    constructor
    · cases as <;>simp [tailPieces]
    · unfold offsetOK;split <;>simp
private theorem afterLen {a:List ℕ} {as:Chunks} {d:ℕ} (le:d ≤ a.length):
    d+(after a as d).flatten.length=(a::as).flatten.length:=by
  unfold after;split <;>simp <;>omega
private theorem memWrite {w:Work} {i j v:ℕ} (h:i≠j):(w.write j v).mem i=w.mem i:=by simp [Work.write,Function.update_of_ne h]
private theorem boundWrite {R i v} {w:Work} (ok:bounded R w) (fit:v<R):bounded R (w.write i v):=by
  intro j hj;by_cases eq:j=i
  · subst j;simpa [Work.write] using fit
  · rw [memWrite eq];exact ok _ hj
private theorem boundAdvance {R pos off len d} {w:Work} (ok:bounded R w) (a:w.mem pos+1<R)
    (b:d<len → w.mem off+d<R) (big:0<R):bounded R (w.advance pos off len d):=by
  unfold Work.advance;split
  next h=>exact boundWrite ok (b h)
  next _=>exact boundWrite (boundWrite ok a) big
private theorem advanceOther {w:Work} {p o len d j:ℕ} (ha:j≠p) (hb:j≠o):
    (w.advance p o len d).mem j=w.mem j:=by
  unfold Work.advance;split <;>simp [memWrite,ha,hb]
private structure Track (R ba bb:ℕ) (ps ks xs ys:Chunks) (w:Work):Prop where
  fit:bounded R w
  baEq:w.mem 0=ba
  bbEq:w.mem 2=bb
  totalA:w.mem 1=ps.length
  totalB:w.mem 3=ks.length
  passed:w.mem 8+xs.flatten.length=w.mem 11
  ixA:w.mem 4 ≤ ps.length
  ixB:w.mem 6 ≤ ks.length
  offA:offsetOK ps (w.mem 4) (w.mem 5)
  offB:offsetOK ks (w.mem 6) (w.mem 7)
  suffixA:lane ps (w.mem 4) (w.mem 5)=xs
  suffixB:lane ks (w.mem 6) (w.mem 7)=ys
  active:w.mem 9=1
private structure Moved (w z:Work) (dx dy d:ℕ):Prop where
  ba:z.mem 0=w.mem 0
  na:z.mem 1=w.mem 1
  bb:z.mem 2=w.mem 2
  nb:z.mem 3=w.mem 3
  ia:z.mem 4=if d<dx then w.mem 4 else w.mem 4+1
  oa:z.mem 5=if d<dx then w.mem 5+d else 0
  ib:z.mem 6=if d<dy then w.mem 6 else w.mem 6+1
  ob:z.mem 7=if d<dy then w.mem 7+d else 0
  common:z.mem 8=w.mem 8+d
  flag:z.mem 9=w.mem 9
  total:z.mem 11=w.mem 11
private theorem moved (w:Work) {dx dy d bit:ℕ} (full:d=min dx dy):
    Moved w (w.next dx dy d bit) dx dy d:=by
  have no:¬d < min dx dy:=by omega
  by_cases a:d<dx <;>by_cases b:d<dy <;>constructor <;>simp [Work.next,no,Work.advance,a,b,Work.write]
private theorem nextTrack {R ba bb d bit:ℕ} {a b:List ℕ} {ps ks as bs:Chunks} {w:Work}
    (tr:Track R ba bb ps ks (a::as) (b::bs) w) (full:d=min a.length b.length)
    (paFit:∀x∈ps,x.length<R) (pbFit:∀x∈ks,x.length<R):
    Track R ba bb ps ks (after a as d) (after b bs d) (w.next a.length b.length d bit):=by
  let z:=w.next a.length b.length d bit
  have mv:Moved w z a.length b.length d:=moved w full
  obtain ⟨x,xa,ax,_⟩:=laneHead tr.suffixA
  obtain ⟨y,yb,by_,_⟩:=laneHead tr.suffixB
  have xl:=paFit x (List.mem_of_getElem? xa)
  have yl:=pbFit y (List.mem_of_getElem? yb)
  have aa:=congrArg List.length ax
  have ab:=congrArg List.length by_
  simp only [List.length_drop] at aa ab
  have da:d ≤ a.length:=by omega
  have db:d ≤ b.length:=by omega
  have xp:=laneLength ps (w.mem 4) (w.mem 5)
  have yp:=laneLength ks (w.mem 6) (w.mem 7)
  rw [tr.suffixA] at xp
  rw [tr.suffixB] at yp
  simp only [List.length_cons] at xp yp
  have xf:=tr.fit 1 (by decide)
  have yf:=tr.fit 3 (by decide)
  have lim:=tr.fit 11 (by decide)
  have total:=tr.passed
  have balance:=afterLen (as:=as) da
  have rz:bounded R z:=by
    let u:=w.write 8 (w.mem 8+d)
    have fu:bounded R u:=boundWrite tr.fit (by omega)
    have p4:u.mem 4=w.mem 4:=memWrite (by decide)
    have p5:u.mem 5=w.mem 5:=memWrite (by decide)
    let v:=u.advance 4 5 a.length d
    have fv:bounded R v:=boundAdvance fu (by rw [p4];have:=tr.totalA;omega) (fun lt=>by rw [p5];omega) (by omega)
    have p6:v.mem 6=w.mem 6:=(advanceOther (by decide) (by decide)).trans (memWrite (by decide))
    have p7:v.mem 7=w.mem 7:=(advanceOther (by decide) (by decide)).trans (memWrite (by decide))
    have final:=boundAdvance (pos:=6) (off:=7) (len:=b.length) (d:=d) fv (by rw [p6];have:=tr.totalB;omega) (fun lt=>by rw [p7];omega) (by omega)
    simpa [z,Work.next,show ¬d < min a.length b.length by omega] using final
  obtain ⟨sa,oa⟩:=laneDrop tr.suffixA da
  obtain ⟨sb,ob⟩:=laneDrop tr.suffixB db
  refine ⟨rz,mv.ba.trans tr.baEq,mv.bb.trans tr.bbEq,mv.na.trans tr.totalA,mv.nb.trans tr.totalB,?_,?_,?_,?_,?_,?_,?_,mv.flag.trans tr.active⟩
  · rw [mv.common,mv.total];omega
  · rw [mv.ia];split <;>omega
  · rw [mv.ib];split <;>omega
  · rwa [mv.ia,mv.oa]
  · rwa [mv.ib,mv.ob]
  · rwa [mv.ia,mv.oa]
  · rwa [mv.ib,mv.ob]
private abbrev Value (R:ℕ) (s:NatState) (e:Expr) (x:ℕ):=e.eval s.mem=x ∧ e.small R s.mem
private theorem vreg {R:ℕ} (s:NatState) (r v:ℕ) (small:r<64) (eq:s.mem r=v) (fit:v<R):Value R s (reg r) v:=⟨eq,Or.inl small,eq ▸ fit⟩
private theorem vlit {R:ℕ} (s:NatState) (v:ℕ) (fit:v<R):Value R s (.lit v) v:=⟨rfl,fit⟩
private theorem vbin {R:ℕ} {s:NatState} (op:RangeTree.RAM.Op) {e f:Expr} {x y:ℕ} (h:Value R s e x) (g:Value R s f y):Value R s (.bin op e f) (op.nat x y):=by
  exact ⟨by change op.nat (e.eval s.mem) (f.eval s.mem)=_;rw [h.1,g.1],h.2,g.2⟩
private theorem slotVal {R g:ℕ} {w:Work} {s:NatState} (st:Stored g s w) (gFit:g<R) (j:ℕ) (jFit:j<R):
    Value R s (slot j) (g+j):=vbin .add (vreg s 6 g (by decide) st.1 gFit) (vlit s j jFit)
private theorem get {R g:ℕ} {w:Work} {s:NatState} (st:Stored g s w) (lo:128 ≤ g) (gFit:g<R) (j:ℕ) (small:j<12) (fit:w.mem j<R):
    Value R s (value j) (w.mem j):=by
  have addr:=slotVal st gFit j (by omega)
  have val:s.mem ((slot j).eval s.mem)=w.mem j:=by rw [addr.1];exact st.2 j small
  exact ⟨val,addr.2,Or.inr (addr.1 ▸ (by omega)),val ▸ fit⟩
private def Guard (g:ℕ) (s t:NatState):Prop:=
  t.input=s.input ∧ t.output=s.output ∧ ∀j,j<g ∨ g+12 ≤ j → t.mem j=s.mem j
private theorem Guard.refl (g:ℕ) (s:NatState):Guard g s s:=⟨rfl,rfl,by simp⟩
private theorem Guard.trans {g:ℕ} {s t u:NatState} (a:Guard g s t) (b:Guard g t u):Guard g s u:=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun j h=>(b.2.2 _ h).trans (a.2.2 _ h)⟩
private theorem write {R g:ℕ} {w:Work} {s:NatState} (st:Stored g s w) (lo:128 ≤ g) (gFit:g<R) (j:ℕ) (small:j<12)
    {e:Expr} {x:ℕ} (v:Value R s e x):
    let t:=s.put (g+j) x
    BEval R (NativeRopePrefix.put j e) s 1 t ∧ Stored g t (w.write j x) ∧ Guard g s t:=by
  intro t
  have addr:=slotVal st gFit j (by omega)
  have run_:BEval R (NativeRopePrefix.put j e) s 1 t:=by
    change BEval _ _ _ _ (s.put (g+j) x);rw [←addr.1,←v.1]
    exact .store addr.2 (Or.inr (addr.1 ▸ (by omega))) v.2
  have away (i:ℕ) (ne:i≠g+j):t.mem i=s.mem i:=by simp [t,NatState.put,Function.update_of_ne ne]
  refine ⟨run_,⟨(away _ (by omega)).trans st.1,?_⟩,rfl,rfl,fun _ h=>away _ (by omega)⟩
  intro i hi
  by_cases eq:i=j
  · subst i;simp [t,Work.write,NatState.put]
  · simpa [Work.write,Function.update_of_ne eq] using (away (g+i) (by omega)).trans (st.2 i hi)
private theorem stopRun {R g n:ℕ} {s:NatState} {w:Work} {e:Expr} (st:Stored g s w) (lo:128 ≤ g) (gt:g<R)
    (val:∀t,Guard g s t → Value R t e n):
    ∃t,BEval R (NativeRopePrefix.stop e) s 2 t ∧ Stored g t (w.stop n) ∧ Guard g s t:=by
  obtain ⟨one,st',fr⟩:=write st lo gt 9 (by decide) (vlit s 0 (by omega))
  obtain ⟨two,after,fs⟩:=write st' lo gt 10 (by decide) (val _ fr)
  exact ⟨_,.seq one (.seq two (.skip _)),after,fr.trans fs⟩
private structure Frame (g h q:ℕ) (s t:NatState):Prop where
  inp:t.input=s.input
  out:t.output=s.output
  keep:∀j,saved g h q j → t.mem j=s.mem j
private theorem Frame.id (g h q:ℕ) (s:NatState):Frame g h q s s:=⟨rfl,rfl,fun _ _=>rfl⟩
private theorem Frame.trans {g h q} {s t u:NatState} (a:Frame g h q s t) (b:Frame g h q t u):Frame g h q s u:=
  ⟨b.inp.trans a.inp,b.out.trans a.out,fun j hj=>(b.keep j hj).trans (a.keep j hj)⟩
private theorem Guard.frame {g h q} {s t:NatState} (a:Guard g s t):Frame g h q s t:=
  ⟨a.1,a.2.1,fun j hj=>a.2.2 _ hj.2.2.1⟩
private def loopCmd (back strict:Bool):=Cmd.whileLt 0 (value 9) (iterate back strict)
private def bitVal (b:Bool):ℕ:=if b then 1 else 0
private def Socket (R g h q B ba bb:ℕ) (back strict:Bool) (ps ks:Chunks) (orig:NatState):Prop:=
  ∀ s w a b as bs,Frame g h q orig s → Stored g s w → Track R ba bb ps ks (a::as) (b::bs) w →
    ∃n t,BEval R (checkPair back strict) s n t ∧ n ≤ B ∧
      Stored g t (w.next a.length b.length (lcp a b) (bitVal (testKey strict a b))) ∧ Frame g h q s t
private theorem cmpLt {R:ℕ} {s:NatState} {e f:Expr} {x y:ℕ} {p q:Cmd} {t:NatState} {n}
    (a:Value R s e x) (b:Value R s f y) (lt:x<y) (path:BEval R p s n t):
    BEval R (.ifLt e f p q) s (1+n) t:=.yes ⟨a.2,b.2⟩ (by rw [a.1,b.1];exact lt) path
private theorem cmpGe {R:ℕ} {s:NatState} {e f:Expr} {x y:ℕ} {p q:Cmd} {t:NatState} {n}
    (a:Value R s e x) (b:Value R s f y) (ge:y ≤ x) (path:BEval R q s n t):
    BEval R (.ifLt e f p q) s (1+n) t:=.no ⟨a.2,b.2⟩ (by rw [a.1,b.1];exact ge) path
private theorem enterLoop {R g:ℕ} {back strict:Bool} {s t u:NatState} {w:Work} {n m}
    (st:Stored g s w) (lo:128 ≤ g) (gt:g<R) (flag:w.mem 9=1) (head_:BEval R (iterate back strict) s n t)
    (tail_:BEval R (loopCmd back strict) t m u):BEval R (loopCmd back strict) s (1+n+m) u:=by
  have v:=get st lo gt 9 (by decide) (by rw [flag];omega)
  exact .more ⟨by change 0<R;omega,v.2⟩ (by change 0 < (value 9).eval s.mem;rw [v.1,flag];decide) head_ tail_
private theorem exitLoop {R g:ℕ} (back strict:Bool) {s:NatState} {w:Work} (st:Stored g s w)
    (lo:128 ≤ g) (gt:g<R) (flag:w.mem 9=0):BEval R (loopCmd back strict) s 1 s:=by
  have v:=get st lo gt 9 (by decide) (by rw [flag];omega)
  exact .stop ⟨by change 0<R;omega,v.2⟩ (by change (value 9).eval s.mem ≤ 0;rw [v.1,flag])
private theorem terminalStep {R g:ℕ} {s:NatState} {w:Work} (back strict:Bool) (st:Stored g s w) (lo:128 ≤ g) (gt:g<R)
    (fit:bounded R w) (finished:w.mem 1 ≤ w.mem 4 ∨ w.mem 3 ≤ w.mem 6):
    let tie:=if strict then 0 else 1
    let bit:=if w.mem 1 ≤ w.mem 4 then tie else if w.mem 8<w.mem 11 then 0 else tie
    ∃n t,BEval R (iterate back strict) s n t ∧ n ≤ 5 ∧ Stored g t (w.stop bit) ∧ Guard g s t:=by
  intro tie bit
  have small:tie<R:=by dsimp only [tie];split <;>omega
  have read (j:ℕ) (hj:j<12):Value R s (value j) (w.mem j):=get st lo gt j hj (fit j hj)
  have last (v:ℕ) (ok:v<R):=stopRun st lo gt (e:=.lit v) (fun u _=>vlit u v ok)
  by_cases a:w.mem 1 ≤ w.mem 4
  · obtain ⟨t,path,wt,fr⟩:=last tie small
    exact ⟨_,t,cmpGe (read 4 (by decide)) (read 1 (by decide)) a path,by decide,by simpa [bit,a] using wt,fr⟩
  · have b:w.mem 3 ≤ w.mem 6:=finished.resolve_left a
    by_cases rem:w.mem 8<w.mem 11
    · obtain ⟨t,path,wt,fr⟩:=last 0 (by omega)
      exact ⟨_,t,cmpLt (read 4 (by decide)) (read 1 (by decide)) (by omega) (cmpGe (read 6 (by decide)) (read 3 (by decide)) b
        (cmpLt (read 8 (by decide)) (read 11 (by decide)) rem path)),by decide,by simpa [bit,a,rem] using wt,fr⟩
    · obtain ⟨t,path,wt,fr⟩:=last tie small
      exact ⟨_,t,cmpLt (read 4 (by decide)) (read 1 (by decide)) (by omega) (cmpGe (read 6 (by decide)) (read 3 (by decide)) b
        (cmpGe (read 8 (by decide)) (read 11 (by decide)) (by omega) path)),by decide,by simpa [bit,a,rem] using wt,fr⟩
private def InputsSame (w z:Work):Prop:=∀i,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=11 → z.mem i=w.mem i
private theorem stopSame (w:Work) (b:ℕ):InputsSame w (w.stop b):=by
  intro i hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;>simp [Work.stop,Work.write]
private theorem nextSame (w:Work) (a b d v:ℕ):InputsSame w (w.next a b d v):=by
  intro i hi
  by_cases cut:d < min a b
  · rcases hi with rfl|rfl|rfl|rfl|rfl <;>simp [Work.next,cut,Work.stop,Work.write]
  · have h4:i≠4:=by omega
    have h5:i≠5:=by omega
    have h6:i≠6:=by omega
    have h7:i≠7:=by omega
    have h8:i≠8:=by omega
    simp [Work.next,cut,advanceOther h4 h5,advanceOther h6 h7,memWrite h8]
private def LoopResult (R g h q B:ℕ) (back strict:Bool) (s:NatState) (w:Work) (z:ℕ) (result:Bool) (count:ℕ):Prop:=
  ∃n t wf,BEval R (loopCmd back strict) s n t ∧ n ≤ 7+(B+4)*count ∧ Stored g t wf ∧
    wf.mem 8=w.mem 8+z ∧ wf.mem 10=bitVal result ∧ InputsSame w wf ∧ Frame g h q s t
private theorem terminalResult {R g h q B:ℕ} {s:NatState} {w:Work} {back strict result:Bool} (st:Stored g s w)
    (lo:128 ≤ g) (gt:g<R) (fit:bounded R w) (flag:w.mem 9=1) (done_:w.mem 1 ≤ w.mem 4 ∨ w.mem 3 ≤ w.mem 6)
    (answer:(if w.mem 1 ≤ w.mem 4 then (if strict then 0 else 1) else if w.mem 8<w.mem 11 then 0 else (if strict then 0 else 1))=bitVal result):
    LoopResult R g h q B back strict s w 0 result 0:=by
  obtain ⟨n,t,path,cost,end_,fr⟩:=terminalStep back strict st lo gt fit done_
  rw [answer] at end_
  have stop:=exitLoop back strict end_ lo gt (by simp [Work.stop,Work.write])
  exact ⟨_,t,_,enterLoop st lo gt flag path stop,by simp;omega,end_,by simp [Work.stop,Work.write],by simp [Work.stop,Work.write],stopSame w _,fr.frame⟩
private theorem paired {R g h q B ba bb:ℕ} {back strict:Bool} {ps ks as bs:Chunks} {a b:List ℕ} {orig s:NatState} {w:Work}
    (lo:128 ≤ g) (gt:g<R) (socket:Socket R g h q B ba bb back strict ps ks orig) (seen:Frame g h q orig s) (st:Stored g s w) (tr:Track R ba bb ps ks (a::as) (b::bs) w):
    ∃n t,BEval R (iterate back strict) s n t ∧ n ≤ B+2 ∧ Stored g t (w.next a.length b.length (lcp a b) (bitVal (testKey strict a b))) ∧ Frame g h q s t:=by
  have read (j:ℕ) (hj:j<12):Value R s (value j) (w.mem j):=get st lo gt j hj (tr.fit j hj)
  have hl:=laneLength ps (w.mem 4) (w.mem 5);rw [tr.suffixA] at hl
  have hr:=laneLength ks (w.mem 6) (w.mem 7);rw [tr.suffixB] at hr
  simp only [List.length_cons] at hl hr
  obtain ⟨n,t,run_,cost,store,frame⟩:=socket s w a b as bs seen st tr
  exact ⟨_,t,cmpLt (read 4 (by decide)) (read 1 (by decide)) (by rw [tr.totalA];omega)
    (cmpLt (read 6 (by decide)) (read 3 (by decide)) (by rw [tr.totalB];omega) run_),by omega,store,frame⟩
private theorem walk {R g h q B ba bb:ℕ} {back strict:Bool} {ps ks xs ys:Chunks} {orig:NatState}
    (lo:128 ≤ g) (gt:g<R) (socket:Socket R g h q B ba bb back strict ps ks orig)
    (paFit:∀x∈ps,x.length<R) (pbFit:∀x∈ks,x.length<R)
    {z count:ℕ} {result:Bool} (trc:Trace strict xs ys z result count) (s:NatState) (w:Work)
    (seen:Frame g h q orig s) (st:Stored g s w) (tr:Track R ba bb ps ks xs ys w):
    LoopResult R g h q B back strict s w z result count:=by
  induction trc generalizing s w with
  | left ys=>
    have h:=laneLength ps (w.mem 4) (w.mem 5);rw [tr.suffixA] at h;simp at h
    have d:w.mem 1 ≤ w.mem 4:=by rw [tr.totalA];omega
    apply terminalResult st lo gt tr.fit tr.active (Or.inl d)
    cases strict <;>simp [bitVal,d]
  | right a as=>
    have h:=laneLength ks (w.mem 6) (w.mem 7);rw [tr.suffixB] at h;simp at h
    have d:w.mem 3 ≤ w.mem 6:=by rw [tr.totalB];omega
    have ax:=laneLength ps (w.mem 4) (w.mem 5);rw [tr.suffixA] at ax;simp only [List.length_cons] at ax
    have alive:¬w.mem 1 ≤ w.mem 4:=by rw [tr.totalA];omega
    apply terminalResult st lo gt tr.fit tr.active (Or.inr d)
    have balance:=tr.passed
    cases ea:(a::as).flatten with
    | nil=>rw [ea] at balance;simp at balance;cases strict <;>simp [bitVal,alive,balance]
    | cons hd tl=>rw [ea] at balance;simp only [List.length_cons] at balance
                  have lt:w.mem 8<w.mem 11:=by omega
                  simp [bitVal,alive,lt]
  | mismatch a b as bs d common early=>
    subst d
    obtain ⟨n,t,step,cost,wt,fr⟩:=paired lo gt socket seen st tr
    have stop:=exitLoop back strict wt lo gt (by simp [Work.next,early,Work.stop,Work.write])
    exact ⟨_,t,_,enterLoop st lo gt tr.active step stop,by simp;omega,wt,by simp [Work.next,early,Work.stop,Work.write],by simp [Work.next,early,Work.stop,Work.write],nextSame w _ _ _ _,fr⟩
  | step a b as bs d z result probes common full rem ih=>
    subst d
    obtain ⟨n,t,step,cost,wt,fr⟩:=paired lo gt socket seen st tr
    have nextTr:=nextTrack (bit:=bitVal (testKey strict a b)) tr full paFit pbFit
    obtain ⟨m,u,v,tail_,budget,uv,depth,bit,same,frame⟩:=ih t _ (seen.trans fr) wt nextTr
    have shift:=(moved (bit:=bitVal (testKey strict a b)) w full).common
    exact ⟨_,u,v,enterLoop st lo gt tr.active step tail_,by rw [Nat.mul_add];omega,uv,by omega,bit,fun i hi=>(same i hi).trans (nextSame _ _ _ _ _ i hi),fr.trans frame⟩
private theorem regFrame {R B top m m' p} (a : Bin) (ok : placed B R top m p a)
    (heap : ∀j,128≤j → j<top → m' j=m j) : placed B R top m' p a := by
  induction a generalizing p with
  | tip k n =>
    obtain ⟨lo,cap,vals,fit⟩:=ok
    refine ⟨lo,cap,?_,fit⟩
    intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),heap (p+5) (by omega) (by omega),heap (p+6) (by omega) (by omega)];exact vals i
  | fork ar a b ia ib =>
    obtain ⟨lo,cap,vals,ha,hb⟩:=ok
    have hl := heap (p+5) (by omega) (by omega)
    have hr := heap (p+6) (by omega) (by omega)
    refine ⟨lo,cap,?_,?_,?_⟩
    · intro i;rw [heap _ (by omega) (by have hi:=i.isLt;omega),hl,hr];exact vals i
    · rw [hl];exact ia ha
    · rw [hr];exact ib hb
private theorem transfer {R q:ℕ} {a:Document} {m m':ℕ→ℕ} (rep:Source R q a m) (frame:∀j,128 ≤ j → j<q → m' j=m j):Source R q a m':=by
  obtain ⟨rt,low,hi,tp,ln,small,inv,tree⟩:=rep
  refine ⟨rt,low,hi,tp,ln,small,?_,?_⟩
  · intro j x had
    have idx:j<a.names.length:=(List.getElem?_eq_some_iff.mp had).choose
    exact (frame _ (by omega) (by omega)).trans (inv j x had)
  · intro nonempty;obtain ⟨t,sz,spell,placed⟩:=tree nonempty
    exact ⟨t,sz,spell,regFrame t placed (fun j lo up=>frame j lo (up.trans_le tp))⟩
private abbrev W:=List ParseSymbol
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
private theorem highScratch {j:ℕ} (lo:128 ≤ j):j∉NativeCatalogProbes.scratch:=by
  simp [NativeCatalogProbes.scratch,NativeCatalogSlice.scratch,NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,NativeLiteralSliceEqual.rowCells,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch];omega
private theorem beginRun {g R:ℕ} {s:NatState} {w:Work} (st:Stored g s w) (lo:128 ≤ g) (gt:g<R):
    ∃t,BEval R NativeRopePrefix.init s 7 t ∧ Stored g t w.initial ∧ Guard g s t:=by
  obtain ⟨c1,s1,f1⟩:=write st lo gt 4 (by decide) (vlit _ 0 (by omega))
  obtain ⟨c2,s2,f2⟩:=write s1 lo gt 5 (by decide) (vlit _ 0 (by omega))
  obtain ⟨c3,s3,f3⟩:=write s2 lo gt 6 (by decide) (vlit _ 0 (by omega))
  obtain ⟨c4,s4,f4⟩:=write s3 lo gt 7 (by decide) (vlit _ 0 (by omega))
  obtain ⟨c5,s5,f5⟩:=write s4 lo gt 8 (by decide) (vlit _ 0 (by omega))
  obtain ⟨c6,s6,f6⟩:=write s5 lo gt 9 (by decide) (vlit _ 1 (by omega))
  obtain ⟨c7,s7,f7⟩:=write s6 lo gt 10 (by decide) (vlit _ 0 (by omega))
  exact ⟨_,.seq c1 (.seq c2 (.seq c3 (.seq c4 (.seq c5 (.seq c6 (.seq c7 (.skip _))))))),s7,
    (((((f1.trans f2).trans f3).trans f4).trans f5).trans f6).trans f7⟩
private theorem freshLane (xs:Chunks):lane xs 0 0=xs ∧ offsetOK xs 0 0:=by
  cases xs <;>simp [lane,tailPieces,offsetOK]
private theorem beginTrack {R:ℕ} (big:1<R) {w:Work} (ps ks:Chunks)
    (pa:w.mem 1=ps.length) (kb:w.mem 3=ks.length) (len:w.mem 11=ps.flatten.length)
    (small:∀i,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=11 → w.mem i<R):
    Track R (w.mem 0) (w.mem 2) ps ks ps ks w.initial:=by
  constructor
  · intro j hj
    interval_cases j <;>simp [Work.initial,Work.write] <;>first | omega | exact small _ (by decide)
  all_goals simp only [Work.initial,Work.write,Function.update_self]
  all_goals simp [pa,kb,len,(freshLane ps).1,(freshLane ps).2,(freshLane ks).1,(freshLane ks).2]
private theorem viewSize (back:Bool) (x:Slice) (h:endpoint back x.doc.word.length x.start x.size):
    (NativeCatalogSlice.view back x).length=x.size:=by
  cases back <;>simp [NativeCatalogSlice.view,oriented,endpoint] at h ⊢ <;>omega
private theorem smallWord {R q base} {back:Bool} {xs:List Slice} {m:ℕ→ℕ}
    (cat:Catalog back R q base xs m):∀l∈xs.map (NativeCatalogSlice.view back),l.length<R:=by
  intro l hl
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hl
  rw [viewSize _ _ (cat.valid _ hx)]
  exact cat.fit _ hx _ (by simp [NativeCatalogSlice.words])
private theorem recoverPiece {back:Bool} {xs:List Slice} {i off:ℕ} {a:List ℕ} {as:Chunks}
    (lo:offsetOK (xs.map (NativeCatalogSlice.view back)) i off) (head_:lane (xs.map (NativeCatalogSlice.view back)) i off=a::as):
    ∃x,xs[i]?=some x ∧ a=(NativeCatalogSlice.view back x).drop off ∧ off ≤ (NativeCatalogSlice.view back x).length:=by
  obtain ⟨src,eq,rest,_⟩:=laneHead head_
  unfold offsetOK at lo;rw [eq] at lo
  simp only [List.getElem?_map] at eq
  cases e:xs[i]? with
  | none=>simp [e] at eq
  | some x=>simp [e] at eq;subst src;exact ⟨x,rfl,rest,lo⟩
private theorem assembleSocket {g h q σ ba bb B depth:ℕ} {ps ks:List Slice} {back strict:Bool} {orig:NatState}
    {name:ParseSymbol→ℕ} {inv:ℕ→ParseSymbol}
    (ql:128 ≤ q) (workspace:q+19 ≤ g) (gf:g+11<cap σ) (header:q+19 ≤ h) (hf:h+5<cap σ) (apart:g+12 ≤ h ∨ h+6 ≤ g)
    (ph:orig.mem 31=h) (dep:orig.mem 18=depth) (scratchptr:orig.mem 37=q) (size:depth<cap σ)
    (ca:Catalog back (cap σ) q ba ps orig.mem) (cb:Catalog back (cap σ) q bb ks orig.mem)
    (dirs:∀x∈ps,∀y∈ks,∃rs:List Round,rs.length=depth ∧ Directory (cap σ) q x.tag y.tag name inv orig.mem x.directory y.directory
      (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs ∧
      ∀u ≤ x.size,∀v ≤ y.size,NativeCatalogProbes.work x y u v rs+12 ≤ B):
    Socket (cap σ) g h q B ba bb back strict (ps.map (NativeCatalogSlice.view back)) (ks.map (NativeCatalogSlice.view back)) orig:=by
  intro s w a b as bs seen st tr
  obtain ⟨x,xe,ax,offA⟩:=recoverPiece tr.offA tr.suffixA
  obtain ⟨y,ye,by_,offB⟩:=recoverPiece tr.offB tr.suffixB
  have xm:=List.mem_of_getElem? xe
  have ym:=List.mem_of_getElem? ye
  have ai:w.mem 4<ps.length:=(List.getElem?_eq_some_iff.mp xe).choose
  have bi:w.mem 6<ks.length:=(List.getElem?_eq_some_iff.mp ye).choose
  have large (j:ℕ) (lo:128 ≤ j) (high:j<q):s.mem j=orig.mem j:=by
    apply seen.keep
    exact ⟨highScratch lo,by simp;omega,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  have regKeep (j:ℕ) (hj:j=18 ∨ j=31 ∨ j=37):s.mem j=orig.mem j:=by
    apply seen.keep
    rcases hj with rfl|rfl|rfl <;>exact ⟨by decide,by decide,Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  have da:atSlice s.mem (w.mem 0+6*w.mem 4) x:=by
    rw [tr.baEq];intro j hj
    exact (large _ (by have:=ca.low;omega) (by have:=ca.extent;omega)).trans (ca.record _ _ xe _ hj)
  have db:atSlice s.mem (w.mem 2+6*w.mem 6) y:=by
    rw [tr.bbEq];intro j hj
    exact (large _ (by have:=cb.low;omega) (by have:=cb.extent;omega)).trans (cb.record _ _ ye _ hj)
  have vx:=viewSize back x (ca.valid x xm)
  have vy:=viewSize back y (cb.valid y ym)
  rw [vx] at offA;rw [vy] at offB
  obtain ⟨rs,rl,dir,time⟩:=dirs _ xm _ ym
  obtain ⟨n,t,path,cost,wt,tin,tout,keep⟩:=native_catalog_cursor_step back strict x y g h q σ rs name inv s w st tr.fit ql workspace gf header hf apart
    (tr.baEq ▸ ca.low) (tr.bbEq ▸ cb.low) (by rw [tr.baEq];have:=ca.extent;omega) (by rw [tr.bbEq];have:=cb.extent;omega)
    ((regKeep _ (by decide)).trans ph) ((regKeep _ (by decide)).trans (dep.trans rl.symm)) ((regKeep _ (by decide)).trans scratchptr)
    (rl ▸ size) da db (ca.fit _ xm) (cb.fit _ ym) (ca.valid _ xm) (cb.valid _ ym) offA offB
    (transfer (ca.text _ xm) large) (transfer (cb.text _ ym) large) (transDirectory _ _ _ _ _ dir large)
  exact ⟨n,t,path,cost.trans (time _ offA _ offB),by simpa only [ax,by_,bitVal,List.length_drop,vx,vy] using wt,⟨tin,tout,keep⟩⟩
private theorem wholeRoom (back strict:Bool):(NativeRopePrefix.run back strict).room:=by
  have raw:=native_raw_symbol_at_ordinal.2.2
  have fwd:=native_persistent_bounded_lce.1.2
  have rev:=native_persistent_bounded_lcs.1.2
  have prob:(probe back strict).room:=by
    cases back <;>cases strict <;>
      dsimp only [probe,loadPair,prefixCmp,NativeAnchorKeyCompare.finish,decideLetters,readRaw,ix,NativeAnchorKeyCompare.field,cmds,Bool.false_eq_true,if_false,if_true,Cmd.room,Expr.need] <;>
        (repeat' first | exact raw | exact fwd | exact rev | apply And.intro | exact True.intro | decide)
  have pick:(checkPair back strict).room:=by
    dsimp only [checkPair,selectPair,consume,NativeRopePrefix.advance,stop,NativeRopePrefix.put,value,slot,NativeAnchorKeyCompare.field,cmds,Cmd.room,Expr.need]
    repeat' first | exact prob | apply And.intro | exact True.intro | decide
  cases strict <;>
    dsimp only [NativeRopePrefix.run,NativeRopePrefix.init,iterate,stop,NativeRopePrefix.put,value,slot,cmds,Cmd.room,Expr.need,Bool.false_eq_true,if_false,if_true] <;>
      (repeat' first | exact pick | apply And.intro | exact True.intro | decide)
theorem solution (back strict:Bool) (ps ks:List Slice) (g h q σ ba bb bound depth:ℕ)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState)
    (ql:128 ≤ q) (workspace:q+19 ≤ g) (gf:g+11<cap σ) (header:q+19 ≤ h) (hf:h+5<cap σ) (apart:g+12 ≤ h ∨ h+6 ≤ g)
    (ph:s.mem 31=h) (dep:s.mem 18=depth) (scratchptr:s.mem 37=q) (size:depth<cap σ)
    (ca:Catalog back (cap σ) q ba ps s.mem) (cb:Catalog back (cap σ) q bb ks s.mem)
    (dirs:∀x∈ps,∀y∈ks,∃rs:List Round,rs.length=depth ∧ Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory
      (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs ∧
      ∀u ≤ x.size,∀v ≤ y.size,NativeCatalogProbes.work x y u v rs+12 ≤ bound)
    (pointer:s.mem 6=g) (pa:s.mem (g+0)=ba) (pn:s.mem (g+1)=ps.length)
    (ka:s.mem (g+2)=bb) (kn:s.mem (g+3)=ks.length)
    (len:s.mem (g+11)=(word back ps).length) (lengthFit:(word back ps).length<cap σ):
    ∃n t,BEval (cap σ) (NativeRopePrefix.run back strict) s n t ∧ n ≤ 16+(bound+4)*(ps.length+ks.length) ∧
      t.mem 23=lcp (word back ps) (word back ks) ∧ t.mem 22=(if testKey strict (word back ps) (word back ks) then 1 else 0) ∧
      t.input=s.input ∧ t.output=s.output ∧ (∀j,saved g h q j → t.mem j=s.mem j) ∧
      (∀i,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=11 → t.mem (g+i)=s.mem (g+i)) ∧
      ∀ (width pc:ℕ) (st:Config width) (P:Program) (ω:ℕ→BitVec width),
        (8*((NativeRopePrefix.run back strict).degree+1))*Nat.clog 2 (σ+3) ≤ width → st.pc=pc → At P pc ((NativeRopePrefix.run back strict).emit.code pc) →
        Matches s (DynApproxIdx.Main.RangeTree.RAM.view st) → ∃ j,j ≤ ((NativeRopePrefix.run back strict).emit.size+2)*n ∧
          (DynBrooks.run P ω st j).pc=pc+(NativeRopePrefix.run back strict).emit.size ∧ Matches t (DynApproxIdx.Main.RangeTree.RAM.view (DynBrooks.run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (DynBrooks.run P ω st i)) ∧ ∀i ≤ j,(DynBrooks.run P ω st i).coinPos=st.coinPos ∧ usedCells (DynBrooks.run P ω st i) ≤ usedCells st+i := by
  let w:Work:=⟨fun i=>s.mem (g+i)⟩
  let A:=ps.map (NativeCatalogSlice.view back)
  let K:=ks.map (NativeCatalogSlice.view back)
  have ws:Stored g s w:=⟨pointer,fun _ _=>rfl⟩
  have ap:w.mem 0=ba:=pa
  have kp:w.mem 2=bb:=ka
  have an:w.mem 1=A.length:=by simpa [A,w] using pn
  have kn':w.mem 3=K.length:=by simpa [K,w] using kn
  have spellA:A.flatten=word back ps:=by simp [A,NativeRopePrefix.word,List.flatMap_def]
  have spellK:K.flatten=word back ks:=by simp [K,NativeRopePrefix.word,List.flatMap_def]
  have length_:w.mem 11=A.flatten.length:=by rw [spellA];exact len
  have allfit:∀i,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=11 → w.mem i<cap σ:=by
    have la:=ca.extent;have lb:=cb.extent
    intro i hi;rcases hi with rfl|rfl|rfl|rfl|rfl
    · rw [ap];omega
    · change s.mem (g+1)<cap σ;rw [pn];omega
    · rw [kp];omega
    · change s.mem (g+3)<cap σ;rw [kn];omega
    · rw [length_,spellA];exact lengthFit
  obtain ⟨u,init_,us,guard⟩:=beginRun (R:=cap σ) ws (by omega) (by omega)
  have ak:=beginTrack (by omega : 1<cap σ) A K an kn' length_ allfit
  rw [ap,kp] at ak
  obtain ⟨j,num,tp⟩:=buildTrace strict _ A K le_rfl
  have socket:=assembleSocket (strict:=strict) ql workspace gf header hf apart ph dep scratchptr size ca cb dirs
  obtain ⟨n,t,z,path,budget,wt,common,bit,same,frame⟩:=walk (by omega) (by omega) socket (smallWord ca) (smallWord cb) tp u w.initial guard.frame us ak
  have lcpLimit:=lcpBound A.flatten K.flatten
  rw [spellA,spellK] at common bit lcpLimit
  have at8:z.mem 8=lcp (word back ps) (word back ks):=by simpa [Work.initial,Work.write] using common
  have at10:z.mem 10=bitVal (testKey strict (word back ps) (word back ks)):=bit
  have vy:=get wt (by omega) (by omega) 8 (by decide) (by omega : z.mem 8<cap σ)
  let a:=t.put 23 (z.mem 8)
  have setA:BEval (cap σ) (.set 23 (value 8)) t 1 a:=by
    change BEval _ _ _ _ (t.put 23 (z.mem 8));rw [←vy.1];exact .set vy.2
  have keepA:Stored g a z:=⟨by simpa [a,NatState.put] using wt.1,fun i hi=>by
    simpa [a,NatState.put,Function.update_of_ne (by omega : g+i≠23)] using wt.2 i hi⟩
  have bitFit:z.mem 10<cap σ:=by rw [at10];unfold bitVal;split <;>omega
  have byVal:=get keepA (by omega) (by omega) 10 (by decide) bitFit
  let v:=a.put 22 (z.mem 10)
  have setB:BEval (cap σ) (.set 22 (value 10)) a 1 v:=by
    change BEval _ _ _ _ (a.put 22 (z.mem 10));rw [←byVal.1];exact .set byVal.2
  have ev:BEval (cap σ) (NativeRopePrefix.run back strict) s (7+(n+(1+(1+0)))) v:=.seq init_ (.seq path (.seq setA (.seq setB (.skip _))))
  have fr:Frame g h q s t:=guard.frame.trans frame
  have count:j ≤ ps.length+ks.length:=by simpa [A,K] using num
  have cost:=Nat.mul_le_mul_left (bound+4) count
  refine ⟨_,v,ev,by omega,by simpa [v,a,NatState.put] using at8,by simpa [v,NatState.put,bitVal] using at10,fr.inp,fr.out,?_,?_,?_⟩
  · intro j hj
    have r22:j≠22:=fun e=>by subst j;exact hj.1 (by decide)
    have r23:j≠23:=fun e=>by subst j;exact hj.1 (by decide)
    simpa [v,a,NatState.put,Function.update_of_ne r22,Function.update_of_ne r23] using fr.keep j hj
  · intro i hi
    have zsame:z.mem i=w.mem i:=by
      rw [same i hi]
      rcases hi with rfl|rfl|rfl|rfl|rfl <;>simp [Work.initial,Work.write]
    have used:i<12:=by omega
    have eq: t.mem (g+i)=s.mem (g+i):=(wt.2 _ used).trans zsame
    simpa [v,a,NatState.put,Function.update_of_ne (by omega : g+i≠22),Function.update_of_ne (by omega : g+i≠23)] using eq
  · intro width pc st P ω wide entry code start
    obtain ⟨j,time,pc',state,inside,peak⟩:=native_command_link _ (wholeRoom back strict) σ width wide s v _ ev P ω pc st entry code start
    exact ⟨j,time,pc',state,fun i hi=>(inside i hi).2.2,peak⟩
